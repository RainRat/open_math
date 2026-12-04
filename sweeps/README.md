# sweeps

Problems from the list found to be settled already somewhere. One file per
source, named after a statement it settles (dots as underscores). The first
lines name every statement it settles, one per line:

    statement: Erdos123.erdos_123
    statement: Erdos123.erdos_123.variants.foo

then the citation and what was checked. `scripts/list_unsolved.py` drops
every statement named here from `problems/unsolved.tsv`.
