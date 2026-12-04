"""Check every proof in Proofs/ against its formal-conjectures statement.

A proof file lives anywhere under Proofs/ (by convention
Proofs/<Source>/<statement name with dots as underscores>.lean). Its first
line names the formal-conjectures statement it settles:

    -- statement: Foo.bar

and inside `namespace OpenMath.Foo.bar` it declares exactly one of

    theorem solved  : type_of% @Foo.bar := ...      -- the statement is true
    theorem refuted : ¬ type_of% @Foo.bar := ...    -- the statement is false

For each file this script writes a small Lean file that
  1. elaborates `example : <statement> := OpenMath.Foo.bar.solved`
     (or the negation for `refuted`), so the proof must match the pinned
     statement exactly, and
  2. prints the axioms the proof uses, which must be a subset of
     propext, Classical.choice and Quot.sound. `sorryAx`, `Lean.ofReduceBool`
     (native_decide) and any home-made axiom fail the check.

Lemma files live under Proofs/Lemmas/ (by convention
Proofs/Lemmas/<statement, dots as underscores>/<Name>.lean, or
Proofs/Lemmas/General/<Name>.lean for tools useful to many problems). They are
stepping stones that proofs import. A lemma file needs no statement header; it
must compile, declare no axiom, and every declaration in it may use only
propext, Classical.choice and Quot.sound.

Usage: python3 scripts/check_proofs.py [Proofs/Foo/bar.lean ...]
With no arguments it checks every file under Proofs/. Exit code 1 on any failure.
"""
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WORK = ROOT / ".check"

PROBE = """import Lean
import %(module)s

open Lean Meta in
run_meta do
  let env ← getEnv
  let stmtName := %(stmt_q)s
  let proofName := %(proof_q)s
  let some s := env.find? stmtName | throwError "statement {stmtName} not found"
  let some p := env.find? proofName | throwError "proof {proofName} not found"
  let some idx := env.getModuleIdxFor? stmtName | throwError "statement is not imported"
  let modName := env.header.moduleNames[idx.toNat]!
  unless (`FormalConjectures).isPrefixOf modName do
    throwError "statement comes from {modName}, not from formal-conjectures"
  unless s.levelParams.isEmpty && p.levelParams.isEmpty do
    throwError "universe-polymorphic statements are not supported yet"
  let goal := if %(negate)s then mkNot s.type else s.type
  unless (← isDefEq p.type goal) do
    throwError "the proof's type is not the pinned statement"
  logInfo "statement matches"

#print axioms %(proof)s
"""


LEMMA_PROBE = """import Lean
import %(module)s

open Lean Meta in
run_meta do
  let env ← getEnv
  let modName := %(module_q)s
  let some idx := env.getModuleIdx? modName | throwError "module {modName} not loaded"
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut bad : Array String := #[]
  for n in names do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        bad := bad.push s!"{n} uses {a}"
  unless bad.isEmpty do
    throwError "disallowed axioms: {bad}"
  logInfo s!"lemmas ok: {names.size} declarations"
"""

LEMMAS = ROOT / "Proofs" / "Lemmas"


def lean_name(path):
    first = path.read_text(encoding="utf-8").splitlines()[:1]
    m = re.match(r"^--\s*statement:\s*(\S+)\s*$", first[0]) if first else None
    return m.group(1) if m else None


def name_literal(name):
    """A Lean `Name` literal for a dotted name, keeping «» components whole."""
    expr = "Name.anonymous"
    for part in re.findall(r"«[^»]*»|[^.]+", name):
        expr = "Name.str (%s) %s" % (expr, json.dumps(part.strip("«»"), ensure_ascii=False))
    return "(%s)" % expr


def module_name(path):
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def build(path):
    run = subprocess.run(["lake", "build", module_name(path)], cwd=ROOT,
                         capture_output=True, text=True)
    if run.returncode != 0:
        return "does not compile:\n" + (run.stdout + run.stderr)[-4000:]
    return None


def check_lemma(path):
    text = path.read_text(encoding="utf-8")
    if re.search(r"^\s*axiom\b", text, re.M):
        return False, "the file declares an axiom"
    err = build(path)
    if err:
        return False, err
    WORK.mkdir(exist_ok=True)
    probe = WORK / "LemmaProbe.lean"
    probe.write_text(LEMMA_PROBE % {"module": module_name(path),
                                    "module_q": name_literal(module_name(path))},
                     encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                         capture_output=True, text=True)
    out = run.stdout + run.stderr
    m = re.search(r"lemmas ok: (\d+) declarations", out)
    if run.returncode != 0 or not m:
        return False, "lemma check failed:\n" + out[-4000:]
    return True, "lemma file, %s declarations, axioms within propext, Classical.choice, Quot.sound" % m.group(1)


def check(path):
    if LEMMAS in path.parents:
        return check_lemma(path)
    name = lean_name(path)
    if not name:
        return False, "the first line must be `-- statement: <formal-conjectures name>`"
    text = path.read_text(encoding="utf-8")
    kinds = [k for k in ("solved", "refuted") if re.search(r"\btheorem\s+%s\b" % k, text)]
    if len(kinds) != 1:
        return False, "declare exactly one of `theorem solved` or `theorem refuted` in namespace OpenMath.%s" % name
    kind = kinds[0]
    if re.search(r"^\s*axiom\b", text, re.M):
        return False, "the file declares an axiom"
    if not re.search(r"^\s*namespace\s+OpenMath\.%s\s*$" % re.escape(name), text, re.M):
        return False, "the file must use `namespace OpenMath.%s`" % name
    err = build(path)
    if err:
        return False, err
    proof = "OpenMath.%s.%s" % (name, kind)
    WORK.mkdir(exist_ok=True)
    probe = WORK / "Probe.lean"
    # Look both declarations up by exact name (no name resolution a proof
    # file could hijack), require the statement to come from formal-conjectures,
    # and require the proof's type to be the statement (or its negation).
    probe.write_text(PROBE % {
        "module": module_name(path), "stmt_q": name_literal(name),
        "proof_q": name_literal(proof), "proof": proof,
        "negate": "true" if kind == "refuted" else "false"}, encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                         capture_output=True, text=True)
    out = run.stdout + run.stderr
    if run.returncode != 0 or "statement matches" not in out:
        return False, "does not prove the pinned statement `%s`:\n%s" % (name, out[-4000:])
    if "does not depend on any axioms" in out:
        return True, "%s (%s), no axioms" % (name, kind)
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        return False, "could not read the axioms:\n" + out[-2000:]
    used = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = used - ALLOWED
    if extra:
        return False, "uses axioms beyond propext, Classical.choice, Quot.sound: %s" % ", ".join(sorted(extra))
    return True, "%s (%s), axioms: %s" % (name, kind, ", ".join(sorted(used)))


def main():
    args = sys.argv[1:]
    files = [ROOT / a for a in args] if args else sorted((ROOT / "Proofs").rglob("*.lean"))
    files = [f.resolve() for f in files if f.suffix == ".lean" and f.exists()]
    if not files:
        print("no proof files to check")
        return 0
    failed = 0
    for f in files:
        ok, msg = check(f)
        print(("PASS " if ok else "FAIL ") + str(f.relative_to(ROOT)) + ": " + msg)
        failed += not ok
    print("%d checked, %d failed" % (len(files), failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
