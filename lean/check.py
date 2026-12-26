"""Build the local library, check theorem dependencies and replay each module."""

import argparse
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(good, detail):
    if not good:
        raise RuntimeError(detail)


def inspect_sources(files):
    declared = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        forbidden = re.search(
            r"\b(sorry|admit|unsafe|sorryAx|axiom|native_decide|extern|implemented_by)\b",
            text,
        )
        require(not forbidden, f"Check the source of {path.name}")
        if path.stem == "D7":
            require(all(s.startswith("import ") for s in text.splitlines() if s), path)
            continue
        # Documentation can begin a line with words such as "theorem".
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        namespaces = re.findall(r"^namespace (\S+)", text, re.M)
        require(len(namespaces) == 1, (path, namespaces))
        for name in re.findall(r"^(?:@\[[^]]*\] )?(?:theorem|lemma) ([^\s(:{]+)", text, re.M):
            declared.append(namespaces[0] + "." + name)
    require(len(declared) == len(set(declared)), "duplicate declaration")
    require({"D7.central_edge", "D7.recover_branches", "D7.diameter_seven"} <= set(declared),
            "required entry points are missing")
    return declared


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--packages", type=Path, help="optional local Lake package overrides")
    cfg = args.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="4")
    if not cfg.packages and (ROOT / "local-packages.json").is_file():
        cfg.packages = ROOT / "local-packages.json"
    env.pop("LEAN_PATH", None)
    lake = ["lake", "--no-ansi", "--no-cache", "--wfail"]
    if cfg.packages:
        lake.append("--packages=" + str(cfg.packages.resolve()))

    def run(*cmd, data=None):
        result = subprocess.run(
            lake + list(cmd), cwd=ROOT, env=env, input=data, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode or re.search(r"(?im)^(?:.*: )?(?:warning|error):", result.stdout):
            sys.stderr.write(result.stdout)
            raise SystemExit(result.returncode or 1)
        return result.stdout

    files = sorted((ROOT / "D7").glob("*.lean"))
    require(files == sorted((ROOT / "D7").rglob("*.lean")), "unexpected nested sources")
    library = files + [ROOT / "D7.lean"]
    names = inspect_sources(library)
    inputs = library + [ROOT / f for f in (
        "Verify.lean", "check.py", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    )]

    def fingerprint():
        h = hashlib.sha256()
        for f in inputs:
            h.update(f.relative_to(ROOT).as_posix().encode() + b"\0")
            h.update(hashlib.sha256(f.read_bytes()).digest())
        return h.hexdigest()

    initial = fingerprint()
    print("Library and check input digest:", initial, flush=True)
    version = run("env", "lean", "--version")
    require("version 4.36.0," in version, version)
    print(version, end="", flush=True)
    print(run("build", "D7"), end="", flush=True)
    report = run("env", "lean", "-j4", "-DwarningAsError=true", "Verify.lean")
    print(report, end="", flush=True)
    compiled = re.search(r"Audited (\d+) compiled constants from (\d+) proof modules", report)
    require(compiled and int(compiled[2]) == len(files), "incomplete umbrella import")
    query = "import D7\n" + "".join(f"#print axioms {name}\n" for name in names)
    raw = run("env", "lean", "-j4", "-DwarningAsError=true", "--stdin", data=query)
    lines = re.findall(
        r"'(\S+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
        raw,
    )
    require(sorted(n for n, _ in lines) == sorted(names), "incomplete axiom dump\n" + raw)
    seen = set()
    for name, s in lines:
        deps = {a.strip() for a in s.split(",") if a.strip()}
        require(deps <= STANDARD, (name, deps - STANDARD))
        seen.update(deps)
    print(f"Checked {len(names)} declarations. Axioms used: {', '.join(sorted(seen))}.", flush=True)
    for f in files:
        mod = "D7." + f.stem
        log = run("env", "leanchecker", "-v", mod)
        require(log.strip() == "replaying " + mod, log)
        print(log, end="", flush=True)
    require(initial == fingerprint(), "the source changed during verification")
    print(f"Passed kernel replay for {len(files)} proof modules.")


if __name__ == "__main__":
    main()
