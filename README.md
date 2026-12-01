# Arithmetic for fully homomorphic encryption in Agda

Constructive proofs about the polynomial arithmetic used by lattice-based FHE schemes (BGV, BFV, CKKS): multiplication in $R_Q=(\mathbb{Z}/Q)[X]/(X^n+1)$ through residue number system (RNS) limbs and through the scalar Chinese remainder theorem (CRT).

**Scope.** This library verifies arithmetic foundations only. It contains no encryption scheme, no correctness theorem for decryption or homomorphic evaluation, and no security statement.

Depends on the Agda standard library 2.4.1, [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra) and [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier); register all three in `~/.agda/libraries`. CI pins agda-polynomial-algebra at `1f31bf1` (branch `negacyclic-crt`) and agda-finite-fourier at `933bd1b` in [agda.yml](.github/workflows/agda.yml).

[Tutorials](TUTORIALS.md) · [Decisions](DECISIONS.md)

## Results

The generic theorems are in agda-polynomial-algebra: `Polynomial.Negacyclic.mul` (product in $R[X]/(X^n+1)$), `Polynomial.Projection.map-mul` (change of coefficients) and `Polynomial.CRT.Split.correct` (scalar CRT). Coefficient rings $\mathbb{Z}/(k+2)$ are agda-finite-fourier's `Algebra.ModuloRing`, on natural-number representatives.

### RNS limbs

[RNS.agda](src/FHE/Arithmetic/RNS.agda).

| Agda | Mathematical content |
|---|---|
| `Limb.hom : IsRingWithoutOneHomomorphism … φ` | For $q\mid Q$, reduction $\mathbb{Z}/Q\to\mathbb{Z}/q$ preserves $+$, $-$, $0$ and $\times$. |
| `Limb.map-mul : ∀ {n} (a b : P.Poly n) → V.map φ (P.mul a b) T.≈ᵖ T.mul (V.map φ a) (V.map φ b)` | Reducing coefficients modulo $q$ commutes with multiplication in $R_Q$. |
| `Example.restore : ∀ x → join (A.φ x) (B.φ x) ≡ Q.normalize x` | For $Q=697=17\cdot 41$, the residues modulo 17 and 41 determine $x \bmod Q$. Checked on all 697 residues. |
| `Example.rns-product : ∀ {n} (a b : Poly n) i → coordinate a b i ≡ Q.normalize (lookup (mul a b) i)` | Multiplying limbwise and reconstructing coefficients gives the product in $R_{697}$, for every $n$. |

### Double CRT

[DoubleCRT.agda](src/FHE/Arithmetic/DoubleCRT.agda), $n=4$, $Q=697$.

| Agda | Mathematical content |
|---|---|
| `double-crt-correct : ∀ a b i → double-crt a b i ≡ Q.normalize (lookup (QP.mul a b) i)` | Eight scalar products at the roots of $X^4+1$ modulo 17 and 41, reconstructed along both axes, give the product in $(\mathbb{Z}/697)[X]/(X^4+1)$. |
| `example-product` | $(600+X^3)(1+200X^3)=600+497X^2+117X^3$, by `refl`. |

### SEAL test vector

[SEAL.agda](src/FHE/Arithmetic/SEAL.agda), $q=1152921504606584833$, $N=2$.

| Agda | Mathematical content |
|---|---|
| `correct`, `reconstruct`, `realize` | Scalar CRT at SEAL's two roots of $X^2+1$. |
| `seal-forward-fixture` | The forward values asserted by SEAL's `NTTTablesTest.NegacyclicNTTTest` for $1+X$. |
| `square-fixture` | $(1+X)^2=2X$ modulo $X^2+1$, computed through the two values. |

## Provenance

| Module | Source | Change |
|---|---|---|
| `FHE.Arithmetic.RNS` | Quest 23 `PolynomialCRT/RNS.agda` | `Modular` replaced by agda-finite-fourier's `Algebra.ModuloRing`. |
| `FHE.Arithmetic.DoubleCRT` | Quest 23 `PolynomialCRT/Examples.agda` (`double-crt`, `double-crt-correct`, `example-product`) | The sum-check verifier example `challenge-example` was not ported; it belongs with the verifier. |
| `FHE.Arithmetic.SEAL` | Quest 23 `PolynomialCRT/SEAL.agda` | None beyond imports. |

Quest 23 is preserved in the cumulative Quest 25 and Quest 26 archives; the files are identical in both.

## Related work

* Microsoft SEAL, [`native/tests/seal/util/ntt.cpp`](https://github.com/microsoft/SEAL/blob/v4.1.2/native/tests/seal/util/ntt.cpp), test `NTTTablesTest.NegacyclicNTTTest`.
* J.-C. Bajard, J. Eynard, M. A. Hasan and V. Zucca, [A Full RNS Variant of FV-like Somewhat Homomorphic Encryption Schemes](https://doi.org/10.1007/978-3-319-69453-5_23), SAC 2016. RNS representation of $R_Q$.
* C. Gentry, S. Halevi and N. P. Smart, [Homomorphic Evaluation of the AES Circuit](https://eprint.iacr.org/2012/099), CRYPTO 2012. Introduces the double-CRT representation.
* Formal developments of FHE in other proof assistants: the Isabelle/HOL [CRYSTALS-Kyber](https://isa-afp.org/entries/CRYSTALS-Kyber.html) entry formalizes the same ring $\mathbb{Z}_q[X]/(X^n+1)$ and its NTT.
