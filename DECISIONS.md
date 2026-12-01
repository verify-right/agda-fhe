# Decision log

**Arithmetic only.** The archived FHE material (Quest 23) proves product correctness for RNS and CRT representations. No archived development defines an FHE scheme, so module names put the results under `FHE.Arithmetic`. Scheme definitions and correctness (encryption, decryption, noise growth) would go under a separate namespace.

**Generic theorems live in agda-polynomial-algebra.** Negacyclic multiplication, change of coefficients and scalar CRT are statements about commutative rings. Only instances with concrete moduli are here.

**Residues as ℕ representatives.** `Algebra.ModuloRing` from agda-finite-fourier compares natural numbers modulo `k + 2`. `normalize` is the coefficient normal form passed to `Polynomial.Negacyclic`, which keeps the closed examples checkable by `refl`.

**Open: general RNS bases.** `Example` reconstructs from two fixed limbs with explicit CRT coefficients and a finite check over all 697 residues. A theorem for an arbitrary list of pairwise coprime moduli would use the integer CRT, which the standard library does not provide.
