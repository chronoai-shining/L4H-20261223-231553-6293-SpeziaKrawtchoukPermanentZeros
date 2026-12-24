# Spezia's order-33 permanent is nonzero

Lean verifies residue 9 modulo 23 for the permanent of the frozen order-33 Krawtchouk matrix. The declarations are in [SpeziaOrder33Nonzero.lean](SpeziaOrder33Nonzero.lean). [Admitted target](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [Stefano Spezia's conjecture](https://oeis.org/A397445)

Put the indices with remainder less than 10 modulo 23 first on both axes. The reduced matrix is block upper triangular. The diagonal blocks of orders 20 and 13 have integer-lift permanents 10,631,535,255,845,776,392,192 and −423,455,421,075,456. Their residues modulo 23 are 10 and 17, whose product has residue 9. The block computation uses the checked Ryser recurrence from the [order-29 proof](../order29/README.md).

Use the pinned Lean and Mathlib environment. From the repository root with its dependency cache available, run the following commands.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
LEAN_PATH="$mathlib_path" sh proof-evidence/order32/replay.sh 33
```
