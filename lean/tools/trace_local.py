"""Index the compiled local dependencies of the diameter-seven proof.

Run after check.py. The TSV contracts generated and non-theorem nodes between
named lemmas. Distances in this contracted graph count theorem-to-theorem steps.
"""
from collections import deque
from graphlib import TopologicalSorter
from pathlib import Path
import fcntl
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MAIN = "D7.diameter_seven"


def closure(start, edges):
    seen = set()
    todo = [start]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges[name] - seen)
    return seen


def source_index():
    modules = {}
    names = {}
    for f in sorted((ROOT / "D7").glob("*.lean")):
        module = "D7." + f.stem
        s = re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S)
        space, = re.findall(r"^namespace (\S+)", s, re.M)
        modules[module] = set(re.findall(r"^import (D7\.\w+)", s, re.M))
        for kind, n in re.findall(r"^(?:@\[[^]]*\] )?(theorem|lemma) ([^\s(:{]+)", s, re.M):
            key = space + "." + n
            if key in names:
                raise ValueError("Duplicate source declaration " + key)
            names[key] = (module, kind)
    modules["D7"] = set(re.findall(r"^import (D7\.\w+)", (ROOT / "D7.lean").read_text(), re.M))
    list(TopologicalSorter(modules).static_order())
    if closure("D7", modules) != set(modules):
        raise ValueError("Unreachable proof source")
    return modules, names


def compiled_index():
    env = dict(os.environ, LEAN_NUM_THREADS="4", GIT_ALLOW_PROTOCOL="file")
    env.pop("LEAN_PATH", None)
    cmd = ["lake", "--no-ansi", "--no-cache", "--wfail"]
    if (ROOT / "local-packages.json").exists():
        cmd.append("--packages=" + str(ROOT / "local-packages.json"))
    cmd += ["env", "lean", "-j4", "-DwarningAsError=true", "tools/TraceLocal.lean"]
    out = subprocess.run(cmd, env=env, cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if out.returncode:
        raise RuntimeError(out.stdout[-2000:])
    owner, deps, thms = {}, {}, set()
    for line in out.stdout.splitlines():
        module, n, kind, typ, body = line.split("\t")
        if n in owner:
            raise ValueError("Duplicate compiled declaration " + n)
        owner[n] = module
        if kind == "thm":
            thms.add(n)
        deps[n] = set(typ.split("|") + body.split("|")) - {""}
    return owner, deps, thms


def named_edges(names, all_edges):
    # Keep exactly the first named results reached along every branch.
    edges = {}
    for start in names:
        seen, found = set(), set()
        todo = list(all_edges[start])
        while todo:
            k = todo.pop()
            if k in names:
                found.add(k)
            elif k not in seen:
                seen.add(k)
                todo.extend(all_edges[k])
        edges[start] = found
    list(TopologicalSorter(edges).static_order())
    return edges


def distances(edges):
    parent, depth = {MAIN: None}, {MAIN: 0}
    todo = deque([MAIN])
    while todo:
        n = todo.popleft()
        for k in sorted(edges[n]):
            if k not in parent:
                parent[k] = n
                depth[k] = depth[n] + 1
                todo.append(k)
    return parent, depth


def main():
    modules, names = source_index()
    owner, deps, thms = compiled_index()
    if set(owner.values()) != set(modules) - {"D7"}:
        raise ValueError("Source and compiled module sets differ")
    for k, (module, _) in names.items():
        if k not in thms or owner[k] != module:
            raise ValueError("Missing or misplaced compiled theorem " + k)
    local = closure(MAIN, deps)
    edges = named_edges(names, deps)
    parent, depth = distances(edges)
    if set(parent) != local.intersection(names):
        raise ValueError("The contracted dependency graph lost results")
    used = {owner[k] for k in local}
    imported = closure("D7.Reconstruction", modules)
    if not used <= imported:
        raise ValueError("Unexpected module dependency")
    logs = ROOT / "logs"
    with (logs / "proof-edges.tsv").open("w", encoding="utf-8") as f:
        print("module", "kind", "name", "distance", "nearest_named_dependencies", sep="\t", file=f)
        for k, (m, kind) in sorted(names.items()):
            print(m, kind, k, depth.get(k, ""), " ".join(sorted(edges[k])), sep="\t", file=f)
    with (logs / "proof-modules.tsv").open("w", encoding="utf-8") as f:
        print("module", "scope", "named", "reached", "local_imports", sep="\t", file=f)
        for m in sorted(set(modules) - {"D7"}):
            group = {k for k in names if owner[k] == m}
            role = "term" if m in used else ("import" if m in imported else "supplement")
            print(m, role, len(group), len(group & local), " ".join(sorted(modules[m])), sep="\t", file=f)
    print("Root", MAIN)
    print("Compiled local constants", len(deps), "reached", len(local))
    print("Named lemmas and theorems", len(names), "reached", len(depth))
    print("Library modules", len(modules)-1, "main import closure", len(imported), "term references", len(used))
    print("Named dependency edges", sum(map(len, edges.values())))
    print("Both the module graph and the named-result graph are acyclic.")
    print("Supplementary modules", *sorted(set(modules)-imported-{"D7"}))
    print("Imported without a local term reference", *sorted(imported-used))
    print()
    for key in ("D7.Trunk.lift", "D7.Trunk.observations", "D7.State.positive_recover",
                "D7.Trunk.one_oriented", "D7.Trunk.double_children", "D7.Zero.bare_one_children",
                "D7.State.Singular.one_tag", "D7.Quiet.recover", "D7.RowRec.star_prepared",
                "D7.Pole.Packet.second_proj", "D7.RowRec.Narrow.cancelled", "D7.Arc.common",
                "D7.RowRec.MixedData.same_children"):
        if key not in parent:
            print("No path to", key)
            continue
        path = []
        while key:
            path.append(key)
            key = parent[key]
        print(" -> ".join(reversed(path)))


if __name__ == "__main__":
    (ROOT / "tmp").mkdir(exist_ok=True)
    (ROOT / "logs").mkdir(exist_ok=True)
    with (ROOT / "tmp/lean.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        main()
