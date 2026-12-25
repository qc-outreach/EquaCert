{-# OPTIONS --safe #-}
-- The Category CNOT, Lemmas B.4 and B.8 (DInv.1 and DInv.4).
module Typed.UniformCopy where

open import Typed.CNOT.Source
open import Typed.CNOT.SourceCopy
open import Typed.CNOT.Exchange
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct ; sound)
open import Typed.CNOT.Routing using (blocks)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym)
open import Relation.Nullary using (¬_)
open C using (Circuit ; _▷_ ; _⊗_)

cocommutative : ∀ n → lift 0 (copy n ▷ swap-blocks n n) ≋ lift 0 (copy n)
cocommutative n = proj₁ (correct (copy n ▷ swap-blocks n n) (copy n)) agree
  where
    agree : (copy n ▷ swap-blocks n n) ≃ copy n
    agree x rewrite copy-ok x = swap-ok x x

separately : ∀ i j → Circuit (i + j) ((i + j) + (i + j))
separately i j = (copy i ⊗ copy j) ▷ exchange i i j j

-- On x ++ y, the parallel copies produce xx yy. Exchange changes
-- this to xy xy, the result of copying the whole register.
uniform : ∀ i j → lift 0 (copy (i + j)) ≋ lift 0 (separately i j)
uniform i j = proj₁ (correct (copy (i + j)) (separately i j)) (blocks i j agree)
  where
    agree : (x : Bits i) (y : Bits j) →
      eval (copy (i + j)) (x ++ y) ≡ eval (separately i j) (x ++ y)
    agree x y rewrite copy-ok (x ++ y)
      | both-ok (copy i) (copy j) x y (copy-ok x) (copy-ok y)
      = sym (exchange-ok x x y y)

module Regression where
  mixed : eval (separately 1 2) (true ∷ false ∷ false ∷ []) ≡
          just (true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ [])
  mixed = refl

  empty-left : eval (separately 0 1) (true ∷ []) ≡ just (true ∷ true ∷ [])
  empty-left = refl

  empty-right : eval (separately 1 0) (false ∷ []) ≡ just (false ∷ false ∷ [])
  empty-right = refl

  empty : eval (separately 0 0) [] ≡ just []
  empty = refl

  -- Without exchange, 01 becomes 0011 instead of 0101.
  exchange-needed : ¬ (lift 0 (copy 2) ≋ lift 0 (copy 1 ⊗ copy 1))
  exchange-needed p with sound (copy 2) (copy 1 ⊗ copy 1) p (false ∷ true ∷ [])
  ... | ()
