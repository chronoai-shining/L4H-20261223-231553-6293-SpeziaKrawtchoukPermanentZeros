# Order 36 Krawtchouk permanent

Spezia’s order-36 Krawtchouk permanent is 10 modulo 11. Put indices with remainder below 3 modulo 11 first on both axes. The lower-left block vanishes in the reduced matrix, and the two diagonal blocks have sizes 12 and 24. Lean checks their permanent residues 4 and 8 through a modular Ryser recurrence. The recurrence can discard a branch when a coordinate of the current row-sum vector is zero and no remaining row changes that coordinate. The block residues agree with the independent order-three tensor computation. [Tensor computation](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8044368811)

The final declarations are `SpeziaOrder36.residue` and `SpeziaOrder36.nonzero` in `SpeziaOrder36Nonzero.lean`. Both depend on `propext`, `Classical.choice` and `Quot.sound`. [Frozen target](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean)

## Replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Replay order 37 first to build the shared modules. In the same Lake environment, set `proof36` and `proof37` to the absolute paths of these two proof directories and run the following.

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env env LEAN_PATH="$proof36:$proof37:$lake_paths" \
      python3 "$proof37/replay.py" --root "$proof36" --jobs 2 SpeziaOrder36Nonzero

The optional generator reproduces the Lean certificate files. Run `python3 generate_modular_certificate.py` from this directory. The new proof material is contributed under CC BY 4.0.
