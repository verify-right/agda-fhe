{-# OPTIONS --safe --without-K #-}
-- Residue number system (RNS) coefficients for R_Q = (ℤ/Q)[X]/(X^n+1).
-- Reducing coefficients modulo a divisor q of Q is a ring homomorphism
-- ℤ/Q → ℤ/q, so it commutes with negacyclic multiplication.
module FHE.Arithmetic.RNS where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.DivMod using (m∣n⇒o%n%m≡o%m; m%n<n)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Properties using (_≟_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
import Data.Vec.Base as V
open import Data.Vec.Properties using (lookup-map)
open import Relation.Nullary.Decidable using (from-yes)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Bundles using (Ring; CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingWithoutOneHomomorphism)
import Algebra.Properties.Group
import Algebra.ModuloRing as M
import Polynomial.Projection
import Polynomial.Negacyclic

-- A limb modulo q = small + 2 of the modulus Q = big + 2.
module Limb (big small : ℕ) (divisor : M.modulus small ∣ M.modulus big) where
  module B = M big
  module S = M small
  module BR = CommutativeRing B.commutativeRing
  module SR = CommutativeRing S.commutativeRing
  module Add = Algebra.Properties.Group SR.+-group
  φ = S.normalize

  reduce-twice : ∀ x → φ (B.normalize x) E.≡ φ x
  reduce-twice x = m∣n⇒o%n%m≡o%m (M.modulus small) (M.modulus big) x divisor

  respects : ∀ {a b} → B._≈_ a b → S._≈_ a b
  respects {a} {b} h = E.trans (E.sym (reduce-twice a)) (E.trans (E.cong φ h) (reduce-twice b))

  neg : ∀ x → S._≈_ (φ (B.negative x)) (S.negative (φ x))
  neg x = Add.inverseˡ-unique (φ (B.negative x)) (φ x)
    (E.trans (E.sym (S.add-remainder (B.negative x) x))
      (respects {B.negative x + x} {0} (B.inverseˡ x)))

  hom : IsRingWithoutOneHomomorphism (Ring.rawRingWithoutOne BR.ring)
    (Ring.rawRingWithoutOne SR.ring) φ
  hom = record { *-homo = λ x y → E.trans (S.remainder-idem (x * y)) (S.mul-remainder x y)
    ; +-isGroupHomomorphism = record { ⁻¹-homo = neg ; isMonoidHomomorphism = record
      { ε-homo = E.refl ; isMagmaHomomorphism = record
        { homo = λ x y → E.trans (S.remainder-idem (x + y)) (S.add-remainder x y)
        ; isRelHomomorphism = record { cong = λ {a} {b} h →
          E.trans (S.remainder-idem a) (E.trans (respects {a} {b} h) (E.sym (S.remainder-idem b))) } } } } }

  module Project = Polynomial.Projection B.commutativeRing S.commutativeRing
    B.normalize B.remainder-idem φ hom
  open Project public using (map-mul)

-- Two limbs, Q = 697 = 17 · 41. Both primes are 1 mod 8, so each limb
-- also has the four roots of X⁴ + 1 used in FHE.Arithmetic.DoubleCRT.
module Example where
  module A = Limb 695 15 (divides 41 E.refl)
  module B = Limb 695 39 (divides 17 E.refl)
  module Q = M 695
  open Polynomial.Negacyclic Q.commutativeRing Q.normalize Q.remainder-idem using (Poly; mul)
  module PA = Polynomial.Negacyclic A.S.commutativeRing (λ x → x) (λ x → E.refl)
  module PB = Polynomial.Negacyclic B.S.commutativeRing (λ x → x) (λ x → E.refl)

  -- CRT reconstruction: 205 ≡ 1 (mod 17), 205 ≡ 0 (mod 41); 493 ≡ 0 (mod 17), 493 ≡ 1 (mod 41).
  join : ℕ → ℕ → ℕ
  join a b = Q.normalize (205 * A.φ a + 493 * B.φ b)

  restore : ∀ x → join (A.φ x) (B.φ x) E.≡ Q.normalize x
  restore x = E.trans (E.cong₂ join (E.sym (A.reduce-twice x)) (E.sym (B.reduce-twice x)))
    (E.subst (λ y → join (A.φ y) (B.φ y) E.≡ y)
      (FP.toℕ-fromℕ< (m%n<n x 697)) (finite (fromℕ< (m%n<n x 697))))
    where
    finite : ∀ (i : Fin 697) → join (A.φ (toℕ i)) (B.φ (toℕ i)) E.≡ toℕ i
    finite = from-yes (FP.all? {n = 697} (λ i → join (A.φ (toℕ i)) (B.φ (toℕ i)) ≟ toℕ i))

  join-cong : ∀ a a′ b b′ → A.S._≈_ a a′ → B.S._≈_ b b′ → join a b E.≡ join a′ b′
  join-cong a a′ b b′ h k = E.cong₂ (λ u v → Q.normalize (205 * u + 493 * v)) h k

  -- Multiply in each limb, then reconstruct each coefficient.
  coordinate : ∀ {n} → Poly n → Poly n → Fin n → ℕ
  coordinate a b i = join (V.lookup (PA.mul (V.map A.φ a) (V.map A.φ b)) i)
                          (V.lookup (PB.mul (V.map B.φ a) (V.map B.φ b)) i)

  rns-product : ∀ {n} (a b : Poly n) i → coordinate a b i E.≡ Q.normalize (V.lookup (mul a b) i)
  rns-product a b i = E.trans
    (join-cong (V.lookup (PA.mul (V.map A.φ a) (V.map A.φ b)) i) (A.φ (V.lookup (mul a b) i))
      (V.lookup (PB.mul (V.map B.φ a) (V.map B.φ b)) i) (B.φ (V.lookup (mul a b) i))
      (E.trans (E.sym (A.map-mul a b i)) (E.cong A.φ (lookup-map i A.φ (mul a b))))
      (E.trans (E.sym (B.map-mul a b i)) (E.cong B.φ (lookup-map i B.φ (mul a b)))))
    (restore (V.lookup (mul a b) i))
