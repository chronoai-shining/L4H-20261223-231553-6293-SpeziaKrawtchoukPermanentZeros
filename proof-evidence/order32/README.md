# Spezia's order-32 permanent is nonzero

Lean verifies residue 2 modulo 7 for the permanent of the frozen order-32 Krawtchouk matrix. The declarations are in [SpeziaOrder32Nonzero.lean](SpeziaOrder32Nonzero.lean). The case belongs to Stefano Spezia's nonvanishing conjecture in OEIS A397445. [Frozen target](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [OEIS A397445](https://oeis.org/A397445)

List indices whose remainder modulo 7 is less than 4 first on both axes. Over ZMod 7 the reordered matrix has a zero lower-left block, with diagonal blocks of orders 20 and 12. The checked permanents of the integer lifts of these blocks are 126,598,788,808,704 and −208,871,424. Their residues are 2 and 1. Multiplying the diagonal-block permanents gives the residue of the entire matrix.

The replay uses the same triangular block identity and verified Ryser formula as the [order-29 proof](../order29/README.md). The generator computes candidate arithmetic certificates. Lean checks the entries against the frozen matrix and verifies every split sum by kernel reduction. From the repository root with the pinned Mathlib dependencies already available, run the following commands.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
LEAN_PATH="$mathlib_path" sh proof-evidence/order32/replay.sh
```

The replay builds the generated proof modules and finishes with an independent kernel replay of the nonvanishing declaration.
