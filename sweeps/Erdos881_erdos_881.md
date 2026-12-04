statement: Erdos881.erdos_881

Answered no. Palomar registry entry PALOMAR-2026-12-03-000121 (registered,
trust high): https://data.palomar-registry.org/api/v1/results?id=PALOMAR-2026-12-03-000121
Source: github.com/max-otc/crx-erdos-881 at commit
41353a7b3b1e9faf39b1360da42099d8e0fd251d.

Its theorem `Erdos881.erdos_881_disproof` is the negation of
`Erdos881.erdos_881`, with `IsMinimalAsymptoticAddBasisOfOrder` defined as in
formal-conjectures. It restates "asymptotic additive basis of order k" as
"eventually every n is a sum of exactly k elements of A (with repetition)",
which is equivalent to formal-conjectures' `Set.IsAsymptoticAddBasisOfOrder`
(the k-fold sumset holds cofinitely; on ℕ cofinite is atTop). Checked
2026-12-04. The counterexample is a basis of order 17 containing 0.
