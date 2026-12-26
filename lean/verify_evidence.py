"""Verify the v2.0.0 sources and recorded checks without Lean or network access."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "logs"
MAIN = "D7.diameter_seven"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = "fd05f6dca07cb50fa14caa557517f0570d46bc17fff8bd6f8dbb02802b605c80"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(name):
    return (LOGS / name).read_text(encoding="utf-8")


def rows(name):
    return list(csv.DictReader(read(name).splitlines(), delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    files = sorted((ROOT / "D7").glob("*.lean"), key=lambda f: f.name)
    items = [p.relative_to(ROOT).as_posix() for p in files]
    require(len(files) == 746, "source count")
    records = {}
    for line in read("verified.sha256").splitlines():
        encoded, name = line.split("  ", 1)
        require(name not in records and re.fullmatch(r"[0-9a-f]{64}", encoded), name)
        records[name] = bytes.fromhex(encoded)
    require(sorted(records) == items, "source manifest")
    source_lines = 0
    names = {}
    for p, key in zip(files, items):
        raw = p.read_bytes()
        require(hashlib.sha256(raw).digest() == records[key], key)
        s = raw.decode("utf-8")
        source_lines += len(s.splitlines())
        require(not re.search(r"\b(sorry|admit|native_decide|unsafe|axiom|sorryAx|extern|implemented_by)\b", s), key)
        s = re.sub(r"/-.*?-/", "", s, flags=re.S)
        ns, = re.findall(r"^namespace (\S+)", s, re.M)
        for n in re.findall(r"^(?:@\[[^]]*\] )?(?:theorem|lemma) ([^\s(:{]+)", s, re.M):
            full = ns + "." + n
            require(full not in names, full)
            names[full] = "D7." + p.stem
    require(source_lines == 70489 and len(names) == 5779 and MAIN in names, "source inventory")
    digest = hashlib.sha256()
    for key in items + ["D7.lean", "Verify.lean", "check.py", "lakefile.toml",
                        "lake-manifest.json", "lean-toolchain"]:
        digest.update(key.encode() + b"\0")
        digest.update(hashlib.sha256((ROOT / key).read_bytes()).digest())
    require(digest.hexdigest() == EXPECTED, "build input fingerprint")
    replay = read("full-replay.log")
    require(replay.startswith("Library and check input digest: " + EXPECTED), "wrong replay inputs")
    require(replay.rstrip().endswith("Passed kernel replay for 746 proof modules."), "replay incomplete")
    require(re.findall(r"^replaying (D7\.\w+)$", replay, re.M) == ["D7." + p.stem for p in files],
            "replayed module list")
    require("Audited 13197 compiled constants from 746 proof modules." in replay, "compiled totals")
    require("Checked 5779 declarations." in replay, "axiom report")
    require("Compared 13197 local declarations in 746 modules. Mismatches 0."
            == read("compare-builds.log").strip(), "build comparison")
    ax = re.findall(r"'(\S+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
                    read("axioms.log"))
    require(sorted(n for n, _ in ax) == sorted(names), "incomplete list of axiom reports")
    for key, s in ax:
        deps = {x.strip() for x in s.split(",") if x.strip()}
        require(deps <= STANDARD and (key != MAIN or deps == STANDARD), key)
    table = rows("proof-edges.tsv")
    require(sorted(r["name"] for r in table) == sorted(names), "named result index")
    edges = {r["name"]: set(r["nearest_named_dependencies"].split()) for r in table}
    require(set(TopologicalSorter(edges).static_order()) == set(names), "unknown dependency")
    dist, front = {MAIN: 0}, [MAIN]
    for n in front:
        for k in edges[n]:
            if k not in dist:
                dist[k] = dist[n] + 1
                front.append(k)
    for r in table:
        k = r["name"]
        require(r["module"] == names[k] and r["distance"] == str(dist.get(k, "")), k)
    require(len(dist) == 5312, "main theorem dependency count")
    modules = rows("proof-modules.tsv")
    require(sorted(r["module"] for r in modules) == sorted("D7." + f.stem for f in files),
            "module index")
    require(sum(r["scope"] == "term" for r in modules) == 709, "term modules")
    require(sum(r["scope"] == "supplement" for r in modules) == 17, "supplementary modules")
    print("Source digests agree for all 746 modules, 70,489 lines and 5,779 named results.")
    print("Recorded kernel replay 746/746. Recorded build comparison 13,197/13,197.")
    print("Axiom reports use only " + ", ".join(sorted(STANDARD)) + ".")
    print("Main theorem dependency index agrees on 709 modules and 5,312 named results.")
    print("This checks source files and recorded evidence. Run check.py for a new kernel replay.")


if __name__ == "__main__":
    main()
