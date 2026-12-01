{-# OPTIONS --safe --without-K #-}
-- Double CRT for (ℤ/697)[X]/(X⁴+1): split coefficients into limbs modulo
-- 17 and 41 (RNS), split each limb polynomial into its values at the four
-- roots of X⁴+1 (scalar CRT), multiply the eight pairs of scalars, and
-- reconstruct along both axes.
module FHE.Arithmetic.DoubleCRT where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map; tabulate)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
open import FHE.Arithmetic.RNS using (module Example)
open Example using (module A; module B; module Q; join; join-cong; rns-product)
import Polynomial.Negacyclic
import Polynomial.Newton
import Polynomial.CRT
module QP = Polynomial.Negacyclic Q.commutativeRing Q.normalize Q.remainder-idem
module PA = Polynomial.Negacyclic A.S.commutativeRing (λ x → x) (λ x → E.refl)
module PB = Polynomial.Negacyclic B.S.commutativeRing (λ x → x) (λ x → E.refl)

private
  module N17 = Polynomial.Newton A.S.commutativeRing
  module N41 = Polynomial.Newton B.S.commutativeRing
  module C17 = Polynomial.CRT A.S.commutativeRing (λ x → x) (λ x → E.refl)
  module C41 = Polynomial.CRT B.S.commutativeRing (λ x → x) (λ x → E.refl)

-- The roots of X⁴+1 are the odd powers of 2 modulo 17 and of 3 modulo 41.
nodes17 nodes41 : Vec ℕ 4
nodes17 = 2 ∷ 8 ∷ 15 ∷ 9 ∷ []
nodes41 = 3 ∷ 27 ∷ 38 ∷ 14 ∷ []

-- Inverses of each later node minus each earlier node.
units17 : N17.Units nodes17
units17 = (λ { F.zero → 3 , E.refl ; (F.suc F.zero) → 4 , E.refl ; (F.suc (F.suc F.zero)) → 5 , E.refl }) ,
  (λ { F.zero → 5 , E.refl ; (F.suc F.zero) → 1 , E.refl }) , (λ { F.zero → 14 , E.refl }) , (λ ()) , tt
units41 : N41.Units nodes41
units41 = (λ { F.zero → 12 , E.refl ; (F.suc F.zero) → 34 , E.refl ; (F.suc (F.suc F.zero)) → 15 , E.refl }) ,
  (λ { F.zero → 15 , E.refl ; (F.suc F.zero) → 22 , E.refl }) , (λ { F.zero → 29 , E.refl }) , (λ ()) , tt

roots17 : ∀ i → A.S._≈_ (lookup nodes17 i N17.^ 4) (A.S.negative 1)
roots17 F.zero = E.refl
roots17 (F.suc F.zero) = E.refl
roots17 (F.suc (F.suc F.zero)) = E.refl
roots17 (F.suc (F.suc (F.suc F.zero))) = E.refl
roots41 : ∀ i → B.S._≈_ (lookup nodes41 i N41.^ 4) (B.S.negative 1)
roots41 F.zero = E.refl
roots41 (F.suc F.zero) = E.refl
roots41 (F.suc (F.suc F.zero)) = E.refl
roots41 (F.suc (F.suc (F.suc F.zero))) = E.refl

module At17 = C17.Split nodes17 units17 roots17
module At41 = C41.Split nodes41 units41 roots41

double-crt : Vec ℕ 4 → Vec ℕ 4 → F.Fin 4 → ℕ
double-crt a b i = join (lookup (At17.multiply (map A.φ a) (map A.φ b)) i)
                        (lookup (At41.multiply (map B.φ a) (map B.φ b)) i)

double-crt-correct : ∀ a b i → double-crt a b i E.≡ Q.normalize (lookup (QP.mul a b) i)
double-crt-correct a b i = E.trans
  (join-cong (lookup (At17.multiply (map A.φ a) (map A.φ b)) i)
    (lookup (PA.mul (map A.φ a) (map A.φ b)) i)
    (lookup (At41.multiply (map B.φ a) (map B.φ b)) i)
    (lookup (PB.mul (map B.φ a) (map B.φ b)) i)
    (At17.correct (map A.φ a) (map A.φ b) i) (At41.correct (map B.φ a) (map B.φ b) i))
  (rns-product a b i)

-- (600 + X³)(1 + 200X³) = 600 + 120001X³ + 200X⁶ ≡ 600 + 497X² + 117X³ (mod 697, X⁴ = -1).
example-product : tabulate (double-crt (600 ∷ 0 ∷ 0 ∷ 1 ∷ []) (1 ∷ 0 ∷ 0 ∷ 200 ∷ []))
  E.≡ 600 ∷ 0 ∷ 497 ∷ 117 ∷ []
example-product = E.refl
