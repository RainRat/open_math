"""Rebuild problems/unsolved.tsv: the open problems still worth attacking.

Input 1: a checkout of google-deepmind/formal-conjectures at the commit pinned
in lakefile.toml. Every theorem tagged `@[category research open ...]` is an
open problem with an exact Lean statement.

Input 2: a text file of statement names already settled elsewhere (proved,
refuted or shown misstated), one per line, so nobody spends compute on them.
Statements named in the leading `statement: <name>` lines of a sweeps/*.md
file are dropped too: that is where the sweep workstream
records what it finds.

Input 3: Proofs/ in this repository: statements settled here are dropped too.

The task column links each problem to its RisingHive task; it is kept from
the existing list, so new rows start with it empty until a task is made.

Usage:
  python3 scripts/list_unsolved.py <formal-conjectures checkout> <settled.txt>
"""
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


def settled_by_sweeps():
    done = set()
    for f in (ROOT / "sweeps").glob("*.md"):
        for line in f.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^statement:\s*(\S+)\s*$", line)
            if not m:
                break
            done.add(m.group(1))
    return done


def main():
    src = pathlib.Path(sys.argv[1]) / "FormalConjectures"
    elsewhere = {l.strip() for l in open(sys.argv[2], encoding="utf-8") if l.strip()}
    elsewhere |= settled_by_sweeps()
    here = settled_here()
    out = ROOT / "problems" / "unsolved.tsv"
    tasks = {}
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines()[1:]:
            cols = line.split("\t")
            if len(cols) > 3:
                tasks[cols[0]] = cols[3]
    rows = [list(r) + [tasks.get(r[0], "")] for r in open_statements(src)
            if r[0] not in elsewhere and r[0] not in here]
    out.parent.mkdir(exist_ok=True)
    out.write_text("statement\timport\tsource\ttask\n" + "".join("\t".join(r) + "\n" for r in rows),
                   encoding="utf-8", newline="\n")
    print("%d unsolved statements written to %s" % (len(rows), out.relative_to(ROOT)))


if __name__ == "__main__":
    main()
