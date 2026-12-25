# Order 41 Krawtchouk permanent

Spezia’s order-41 permanent is 26 modulo 31. Place indices with remainder below 10 modulo 31 first on both axes. The lower-left block vanishes over the field of 31 elements. The diagonal blocks have sizes 20 and 21 and their permanent residues are 24 and 14. [Frozen matrix and conjecture](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [Stefano Spezia’s source](https://oeis.org/A397445)

The modular Ryser recurrence certifies the two block residues. It uses the triangular-permanent and Ryser identities from the earlier certificates. The final declarations are `SpeziaOrder41.residue` and `SpeziaOrder41.nonzero`. [Earlier proof and credit](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8034461143)

## Replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the pinned Lake environment, set `proof_dir` to the absolute path of this directory and run

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env env LEAN_PATH="$proof_dir:$lake_paths" \
      python3 "$proof_dir/replay.py" --root "$proof_dir" --jobs 2 Order41Audit

The bundled `Target.lean` has SHA-256 `2e5c95f77d8992d2e929ca86ecf9aaa3bd4b9c2c2591ef6d7f4c5bea05a17a32`. The optional generator reproduces the Lean certificate sources. Run it from this directory with `python3 generate_modular_certificate.py`.

The replay built all 157 modules of the nonvanishing certificate and passed `leanchecker`. The exact residue and nonvanishing depend on `propext`, `Classical.choice` and `Quot.sound`. The new proof material is shared under CC BY 4.0. The all-order nonvanishing question remains open.
