"""Run the independent verification suite using only the standard library."""

import sys
from argparse import ArgumentParser
from importlib import import_module
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

GROUPS = (
    "trees",
    "identities",
    "budgets",
    "shifts",
    "moments",
    "pools",
    "layers",
    "forests",
    "transverse",
    "boundaries",
    "ratios",
    "incidence",
    "operators",
    "brute",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--extended",
        action="store_true",
        help="enumerate through order 22 and literal masks through order 14",
    )
    parser.add_argument(
        "--only",
        choices=GROUPS,
        nargs="+",
        metavar="GROUP",
        help="select from " + ", ".join(GROUPS),
    )
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions are required. Run Python without -O or -OO.")
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later.")
    chosen = args.only or GROUPS
    for name in chosen:
        print(f"[{name}]", flush=True)
        mod = import_module(name)
        if name == "trees":
            mod.sanity()
        elif name == "brute" and args.extended:
            mod.run(22, 14)
        else:
            mod.run()
    print(f"Passed {len(chosen)} verification groups.", flush=True)


if __name__ == "__main__":
    main()
