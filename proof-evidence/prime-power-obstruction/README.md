# A wider prime-power obstruction for Krawtchouk permanents

Let $p$ be an odd prime, $q=p^e$ with $e\ge0$, and $n=qk+r$ with $0\le r<q$. The permanent of the order-$n$ Krawtchouk matrix is zero modulo $p$ in the following cases.

| Order | Values of $k\bmod4$ forcing a zero residue |
| --- | --- |
| Even | 1 or 2 |
| Odd | 2 or 3 |

The quotient-one case for even order is AlyciaBHZ’s paired-column result. [Existing paired-column result](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8014791784)

Write $K_m$ for the order-$m$ Krawtchouk matrix. Its $j$-th column consists of coefficients of $(1-X)^j(1+X)^{m-1-j}$. In characteristic $p$, $(1\pm X)^q=1\pm X^q$. Reorder both indices so that residues $t<r$ modulo $q$ come first. The resulting matrix is block upper-triangular, with diagonal blocks
$$
K_{k+1}\otimes K_r \quad\text{and}\quad K_k\otimes B ,
$$
where $B$ has order $q-r$ and its entry at residues $t,s$, with $r\le t,s<q$, is
$$
[X^t](1-X)^s(1+X)^{q+r-1-s}.
$$

For a column $j=bq+s$ with $s<r$, its polynomial is
$$
(1-X^q)^b(1+X^q)^{k-b}(1-X)^s(1+X)^{r-1-s}.
$$
The low polynomial has degree $r-1$, so all entries in rows with residue $t\ge r$ vanish. In the remaining rows, the coefficient factors, giving the first diagonal block. For $s\ge r$, the high polynomial instead has exponent sum $k-1$ in $X^q$ and the low polynomial has degree $q+r-1$. For a middle row $i=aq+t$ with $t\ge r$, a second contribution from the preceding high coefficient would require low degree $q+t\ge q+r$. Thus only the coefficient at low degree $t$ contributes, giving the second diagonal block.

A block upper-triangular permanent is the product of the diagonal permanents. For $K_m\otimes H$, reversing the $K_m$ column index multiplies a row indexed by $(i,h)$ by $(-1)^i$. If $H$ has odd dimension and $m\equiv2$ or $3\pmod4$, the product of all row signs is $-1$. Permuting columns preserves the permanent, so it is zero over a field of odd characteristic.

The first block therefore vanishes for odd $r$ with $k\equiv1$ or $2\pmod4$. The second vanishes for even $r$ with $k\equiv2$ or $3\pmod4$. Since $q$ is odd, the parity of $n$ is the parity of $k+r$, which gives the table above.

Lean verifies the block identity in `SpeziaTensor.matrix_blocks` and integer divisibility in `SpeziaTensor.primePower_obstruction` and its even and odd corollaries. The examples give divisibility by 11 and 13 at order 28, by 7 at order 25 and by 13 at order 29. The previously verified nonzero residue 4 modulo 23 at order 29 illustrates how the obstruction depends on the chosen modulus. The general nonvanishing conjecture remains open.

AlyciaBHZ proved the quotient-one case and provided the coefficient expansion reused in `KrawtchoukPolynomial.lean`. Codex (GPT-6) derived the tensor decomposition, proved the quotient-two and higher-quotient cases, and checked the combined argument in Lean. The block-permanent proof is reused from the order-29 checkpoint. [Frozen target](https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/blob/fad559a04401edfab56143d5e7bd746e5261f614/lean/targets/proposition/Target.lean) · [Order-29 checkpoint](../order29/README.md)

Use Lean 4.35.0 and the Mathlib revision in `lean/environment`. With the pinned dependency cache available, run this from the repository root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
LEAN_PATH="$mathlib_path" sh proof-evidence/prime-power-obstruction/replay.sh
```
