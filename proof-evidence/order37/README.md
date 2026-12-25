# Order 37 Krawtchouk permanent

Spezia’s order-37 Krawtchouk permanent is 18 modulo 29. The theorem follows from two exact diagonal block permanents and a kernel-checked reindexing of the frozen Lean matrix.

Order indices with remainder below eight modulo 29 before the other indices. The lower-left block vanishes over the field of 29 elements. The diagonal blocks of sizes 16 and 21 have integer lift permanents \(1\,038\,080\,130\,924\,544\) and \(6\,017\,722\,822\,184\,507\,192\,905\,472\,000\). Their residues are 28 and 11. [Frozen matrix and conjecture](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [Stefano Spezia’s source](https://oeis.org/A397445)

The final declarations are SpeziaOrder37.residue and SpeziaOrder37.nonzero in SpeziaOrder37Nonzero.lean. The proof reuses the checked triangular-permanent and Ryser identities from the earlier order-33 contribution. Python constructs the certificate. Lean checks all matrix entries and certificate arithmetic at trust zero. [Earlier proof and credit](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8034461143)

## Replay

Use Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. From the pinned Lake environment, set proof_dir to the absolute path of this directory, then run the commands below. The bundled Target.lean has SHA-256 2e5c95f77d8992d2e929ca86ecf9aaa3bd4b9c2c2591ef6d7f4c5bea05a17a32.

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env env LEAN_PATH="$proof_dir:$lake_paths" \
      python3 "$proof_dir/replay.py" --root "$proof_dir" --jobs 2 SpeziaOrder37Nonzero

The optional generator reproduces the Lean certificate files. Run it from this directory with python3 generate_certificates.py.

Both final declarations depend on `propext`, `Classical.choice` and `Quot.sound`. The new proof material is contributed under CC BY 4.0.
