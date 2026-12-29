{-# OPTIONS --safe --cubical-compatible #-}

-- Block diagonal sum on binary-register matrices, including scalars.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Control.BlockControl (S : CommutativeSemiring 0ℓ 0ℓ) where

open CommutativeSemiring S
open import Data.Bool.Base using (false ; true)
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Vec.Base using (_∷_)
open import Circuit.Semantics.Matrices S
open import Circuit.Control.Control using (Choice)

private variable
  n : ℕ

branch : Mat n n → Mat n n → Mat (suc n) (suc n)
branch f g (false ∷ x) (false ∷ y) = f x y
branch f g (true  ∷ x) (true  ∷ y) = g x y
branch f g (false ∷ x) (true  ∷ y) = 0#
branch f g (true  ∷ x) (false ∷ y) = 0#

respect : ∀ {f g h k : Mat n n} → f ∼ h → g ∼ k → branch f g ∼ branch h k
respect p q (false ∷ x) (false ∷ y) = p x y
respect p q (true ∷ x) (true ∷ y) = q x y
respect p q (false ∷ x) (true ∷ y) = refl
respect p q (true ∷ x) (false ∷ y) = refl

idle : branch (δ {n}) δ ∼ δ
idle (false ∷ x) (false ∷ y) = refl
idle (true ∷ x) (true ∷ y) = refl
idle (true ∷ x) (false ∷ y) = refl
idle (false ∷ x) (true ∷ y) = refl

zero-product : ∀ n → sum n (λ _ → 0# * 0#) ≈ 0#
zero-product n = trans (congΣ n (λ _ → zeroˡ 0#)) (zeroΣ n)

compose : (f g h k : Mat n n) → branch f g ≫ branch h k ∼ branch (f ≫ h) (g ≫ k)
compose {n} f g h k (false ∷ x) (false ∷ y) =
  trans (+-cong refl (zero-product n)) (+-identityʳ _)
compose {n} f g h k (true ∷ x) (true ∷ y) =
  trans (+-cong (zero-product n) refl) (+-identityˡ _)
compose {n} f g h k (false ∷ x) (true ∷ y) =
  trans (+-cong (trans (congΣ n λ z → zeroʳ (f x z)) (zeroΣ n))
                (trans (congΣ n λ z → zeroˡ (k z y)) (zeroΣ n))) (+-identityˡ _)
compose {n} f g h k (true ∷ x) (false ∷ y) =
  trans (+-cong (trans (congΣ n λ z → zeroˡ (h z y)) (zeroΣ n))
                (trans (congΣ n λ z → zeroʳ (g x z)) (zeroΣ n))) (+-identityˡ _)

choice : Choice model
choice = record
  { choose = branch
  ; cong = respect
  ; idle = idle
  ; compose = λ {f = f} {g} {h} {k} → compose f g h k
  }
