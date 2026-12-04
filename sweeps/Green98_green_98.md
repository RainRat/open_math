statement: Green98.green_98

Disproved. Palomar registry entry PALOMAR-2026-12-04-000070 (registered,
trust high): https://data.palomar-registry.org/api/v1/results?id=PALOMAR-2026-12-04-000070
Source: github.com/hhmm-umr/artin-quintic-counterexample at commit
ee1929c4d2b96e86f11b0954eb072a0b0ba7cb07.

Its theorem `Green98.disproof_green_98 : ¬ (∀ d : ℕ, Odd d → 3 ≤ d → nu d = d ^ 2)`
is the negation of `Green98.green_98`, and its definitions `HasNontrivialZero`
and `nu` are word for word the ones in formal-conjectures'
GreensOpenProblems/98.lean (checked 2026-12-04). The counterexample is an
explicit quintic form in 27 variables with no nontrivial 2-adic zero.

`Green98.green_98.variants.order` (the growth rate of nu) is not settled by
this and stays on the list.
