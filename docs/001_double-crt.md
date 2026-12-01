# Double-CRT multiplication

FHE schemes multiply polynomials in $R_Q=(\mathbb{Z}/Q)[X]/(X^n+1)$ with a large $Q$. Implementations avoid big-integer arithmetic by splitting twice. This tutorial follows `FHE.Arithmetic.DoubleCRT`, where $Q=697$ and $n=4$.

## First axis: coefficients

$697=17\cdot 41$. By the Chinese remainder theorem for integers, a residue $x \bmod 697$ is determined by $x \bmod 17$ and $x \bmod 41$:

$$
x \equiv 205\,(x \bmod 17) + 493\,(x \bmod 41) \pmod{697},
$$

because $205\equiv 1 \pmod{17}$, $205\equiv 0 \pmod{41}$, and the reverse holds for $493$. `Example.restore` checks this for all 697 residues.

Reducing every coefficient modulo 17 is a ring homomorphism $\mathbb{Z}/697\to\mathbb{Z}/17$. By `Polynomial.Projection.map-mul`, it commutes with multiplication in $R_Q$. So we may multiply the two reduced polynomials in $(\mathbb{Z}/17)[X]/(X^4+1)$ and in $(\mathbb{Z}/41)[X]/(X^4+1)$, then reconstruct each coefficient (`rns-product`).

## Second axis: values

Both 17 and 41 are $1 \bmod 8$, so $X^4+1$ has four roots in each field. Modulo 17 they are $2, 8, 15, 9$, the odd powers of 2:

$$
2^4 = 16 \equiv -1 \pmod{17}.
$$

Evaluation at these four roots is multiplicative (`Polynomial.Negacyclic.negacyclic-mul-eval`), and Newton interpolation inverts it (`Polynomial.CRT.Split`). Interpolation needs inverses of the six differences between roots; `units17` supplies them, each checked by `refl`.

## Together

`double-crt a b i` reduces $a$ and $b$ modulo 17 and 41, evaluates at four roots in each field, multiplies eight pairs of scalars, interpolates two polynomials and combines coefficient $i$. `double-crt-correct` proves the result equals coefficient $i$ of the product in $R_{697}$ for all inputs. For example,

$$
(600+X^3)(1+200X^3)=600+120001X^3+200X^6 \equiv 600+497X^2+117X^3,
$$

using $X^6=-X^2$, $-200\equiv 497$ and $120001\equiv 117$ modulo 697.

In practice the evaluations are computed by a number-theoretic transform, which agda-finite-fourier treats separately; the correctness argument here does not depend on how they are computed.

## References

* C. Gentry, S. Halevi and N. P. Smart, [Homomorphic Evaluation of the AES Circuit](https://eprint.iacr.org/2012/099), §2 (double-CRT representation).
* [Chinese remainder theorem](https://en.wikipedia.org/wiki/Chinese_remainder_theorem).
