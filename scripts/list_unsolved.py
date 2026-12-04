"""Rebuild problems/unsolved.tsv: the open problems still worth attacking.

Input 1: a checkout of google-deepmind/formal-conjectures at the commit pinned
in lakefile.toml. Every theorem tagged `@[category research open ...]` is an
open problem with an exact Lean statement.

Input 2: a JSON list of statements already settled elsewhere (proved,
refuted, shown misstated, or with a proof awaiting review), so nobody spends
compute on them. Currently taken from https://lefttosolve.com/api/solved,
which is used only as a list.

Input 3: Proofs/ in this repository: statements settled here are dropped too.

Usage:
  python3 scripts/list_unsolved.py <formal-conjectures checkout> <solved.json>
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ATTR = re.compile(r"@\[[^\]]*\bcategory\s+research\s+open\b")
DECL = re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:(\[{]+)")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def import_name(parts):
    return ".".join(p if IDENT.fullmatch(p) else "«%s»" % p for p in parts)


def open_statements(src):
    for f in sorted(src.rglob("*.lean")):
        namespaces, tagged = [], False
        for line in f.read_text(encoding="utf-8").splitlines():
            s = line.strip()
            m = re.match(r"^namespace\s+(\S+)", s)
            if m:
                namespaces.append(m.group(1))
                continue
            m = re.match(r"^end\s+(\S+)\s*$", s)
            if m and namespaces and namespaces[-1] == m.group(1):
                namespaces.pop()
                continue
            if ATTR.search(s):
                tagged = True
            m = DECL.match(line)
            if m:
                if tagged:
                    name = m.group(1)
                    full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(namespaces + [name])
                    parts = f.relative_to(src.parent).with_suffix("").parts
                    yield full, import_name(parts), parts[1]
                tagged = False


def settled_here():
    done = set()
    for f in (ROOT / "Proofs").rglob("*.lean"):
        first = f.read_text(encoding="utf-8").splitlines()[:1]
        m = re.match(r"^--\s*statement:\s*(\S+)", first[0]) if first else None
        if m:
            done.add(m.group(1))
    return done


def main():
    src = pathlib.Path(sys.argv[1]) / "FormalConjectures"
    data = json.load(open(sys.argv[2], encoding="utf-8"))
    elsewhere = {r["problem_id"] for r in data["solved"] if not r.get("step")}
    here = settled_here()
    rows = [r for r in open_statements(src) if r[0] not in elsewhere and r[0] not in here]
    out = ROOT / "problems" / "unsolved.tsv"
    out.parent.mkdir(exist_ok=True)
    out.write_text("statement\timport\tsource\n" + "".join("\t".join(r) + "\n" for r in rows),
                   encoding="utf-8", newline="\n")
    print("%d unsolved statements written to %s" % (len(rows), out.relative_to(ROOT)))


if __name__ == "__main__":
    main()
