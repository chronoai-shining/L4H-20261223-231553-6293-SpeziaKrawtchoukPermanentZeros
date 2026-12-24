# Spezia's order-29 permanent is nonzero

Lean proves that the permanent of the frozen order-29 Krawtchouk matrix has residue 4 modulo 23. The final declarations are `SpeziaMod29.residue29` and `SpeziaMod29.order29_nonzero`. The source is Stefano Spezia's conjecture about Krawtchouk permanents in OEIS A397445. [Frozen target](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [OEIS A397445](https://oeis.org/A397445)

The proof reindexes the rows and columns by listing indices 0 through 5 and 23 through 28 first, followed by indices 6 through 22. Modulo 23 the lower-left block is zero. The upper-left block comes from the paired columns in AlyciaBHZ's modular argument. The checked integer lifts of the two diagonal blocks have permanents 149,176,320 and 50,018,263,281,203,200. Their residues are 22 and 19, so their product has residue 4. [Paired-column argument](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8014791784)

The block-permanent proof adapts the block-determinant proof in the pinned Mathlib. The verified Ryser formula and its evaluation bridge are reused from the accepted Spezia table proof. Codex (GPT-6) prepared and replayed the block and arithmetic certificates. [Existing Ryser proof](https://github.com/lean4human/L4H-20261223-231553-6290-SpeziaKrawtchoukPermanentTable/blob/8447586ed3ee50052c58b05a7a542b9c73f0db82/lean/proofs/proposition/Modules/Ryser.lean) · [Pinned block-determinant proof](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L677)

Use Lean 4.35.0 and the Mathlib revision in `lean/environment`. With the pinned dependency cache available, run this from the repository root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
LEAN_PATH="$mathlib_path" sh proof-evidence/order29/replay.sh
```

The proof settles one additional order in the nonvanishing direction.
