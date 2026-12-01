{-# OPTIONS --safe --without-K #-}
-- The negacyclic NTT test of Microsoft SEAL, NTTTablesTest.NegacyclicNTTTest:
-- q = 0xffffffffffc0001 = 1152921504606584833 and N = 2.
module FHE.Arithmetic.SEAL where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map; tabulate)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
import Algebra.ModuloRing 1152921504606584831 as R
import Polynomial.Newton R.commutativeRing as N
import Polynomial.CRT R.commutativeRing R.normalize R.remainder-idem as C

-- The two roots of X² + 1 used by SEAL.
nodes : Vec ℕ 2
nodes = 288794978602139552 ∷ 864126526004445281 ∷ []

units : N.Units nodes
units = (λ { F.zero → 144397489301069776 , E.refl }) , (λ ()) , tt

roots : ∀ i → R._≈_ (lookup nodes i N.^ 2) (R.negative 1)
roots F.zero = E.refl
roots (F.suc F.zero) = E.refl

module Limb = C.Split nodes units roots
open Limb public using (correct; reconstruct; realize)

one-plus-X : Vec ℕ 2
one-plus-X = 1 ∷ 1 ∷ []

-- The forward values asserted by the SEAL test, in its order.
seal-forward-fixture : map R.normalize (tabulate (Limb.values one-plus-X))
  E.≡ 288794978602139553 ∷ 864126526004445282 ∷ []
seal-forward-fixture = E.refl

-- (1 + X)² = 2X modulo X² + 1.
square-fixture : map R.normalize (Limb.multiply one-plus-X one-plus-X) E.≡ 0 ∷ 2 ∷ []
square-fixture = E.refl
