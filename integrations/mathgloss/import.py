"""Read a local MathGloss database. No scraping or online lookups."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import urlsplit, unquote

# Only exact reviewed (QID, declaration) pairs receive local annotations.
# Never copy a general Wikidata label to a more specialized declaration.
ANNOTATIONS = {
    ("Q1172412", "Field"): ("域", "𝔽", "非零元素构成乘法交换群。", []),
    ("Q1194212", "RingHom"): ("环同态", "→+*", "保持零、单位、加法及乘法。", []),
    ("Q1491995", "ConnectedSpace"): ("连通空间", "", "非空，不能分成两个不交的非空开集。", []),
    ("Q1514741", "Set"): ("集合", "", "指定元素类型。", []),
    ("Q15846555", "CompleteSpace"): ("完备空间", "", "每个柯西滤子收敛。", []),
    ("Q161172", "Ring"): ("环", "", "乘法有单位，满足分配律。", []),
    ("Q18848", "Module"): ("模", "", "指定标量半环及加法交换幺半群。", []),
    ("Q208237", "Monoid"): ("幺半群", "", "结合运算及双侧单位元。", []),
    ("Q3754530", "IsClosedMap"): ("闭映射", "", "每个闭集的像为闭集。", []),
    ("Q466109", "Subgroup"): ("子群", "≤", "包含单位元，对乘法和取逆封闭。", []),
    ("Q56653513", "IsOpenMap"): ("开映射", "", "每个开集的像为开集。", []),
    ("Q83478", "Group"): ("群", "", "幺半群中每个元素可逆。", []),
    ("Q929536", "Subring"): ("子环", "", "含单位元，对加法、取负及乘法封闭。", []),

    ("Q179899", "TopologicalSpace"): ("拓扑空间", "τ", "指定开集族，包含全集，对有限交及任意并封闭。", ["Q170058"]),
    ("Q170058", "Continuous"): ("连续映射", "C(X,Y)", "给定两端拓扑，目标中每个开集的原像都是开集。", ["Q179899"]),
    ("Q180953", "MetricSpace"): ("度量空间", "d", "距离满足正定性、对称性和三角不等式。", ["Q179899"]),
    ("Q1046291", "IsTopologicalGroup"): ("拓扑群", "", "给定群与拓扑，乘法与取逆连续。", ["Q179899", "Q170058"]),
}


def candidates(database, revision, reviewed=False):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Expected a full MathGloss commit ID.")
    with database.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream):
            qid, link = row["Wikidata ID"], row["Mathlib Link"]
            url = urlsplit(link)
            decl = unquote(url.fragment)
            if (not re.fullmatch(r"Q[1-9][0-9]*", qid)
                    or url.scheme != "https" or url.netloc != "leanprover-community.github.io"
                    or not url.path.startswith("/mathlib4_docs/Mathlib/")
                    or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", decl)):
                continue
            note = ANNOTATIONS.get((qid, decl))
            if reviewed and not note:
                continue
            zh, symbol, conditions, related = note or ("", "", "", [])
            yield dict(qid=qid, declaration=decl, en=row["Mathlib Name"], zh=zh, symbol=symbol,
                       conditions=conditions, related=related, documentation=link,
                       status="candidate", literature=[row[k] for k in ("BCT Link", "Context Link")
                                                       if row.get(k, "").startswith("https://")])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("database", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--reviewed", action="store_true")
    args = parser.parse_args()
    print(json.dumps(dict(source="https://github.com/MathGloss/MathGloss", revision=args.revision,
                          license="MIT (repository), external sources retain their own terms",
                          sha256=hashlib.sha256(args.database.read_bytes()).hexdigest(),
                          entries=list(candidates(args.database, args.revision, args.reviewed))),
                     indent=2, ensure_ascii=False))
