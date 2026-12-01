"""Read signatures from the exact installed Lean environment; no AI required."""
import argparse
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import declaration_signatures

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="+")
    parser.add_argument("--import", dest="imports", action="append", default=[])
    parser.add_argument("--project", type=Path, help="Trusted, built Lake project")
    args = parser.parse_args()
    result = declaration_signatures(args.names, args.imports, args.project.resolve() if args.project else None)
    print(json.dumps(result, ensure_ascii=False, indent=2))
