------------------------------------------------------------------------
-- Presentations of groups
--
-- Integer vectors indexed by bit strings, split at the first bit
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Vectors where

open import Data.Integer.Base as ℤ using (ℤ ; 1ℤ ; -_ ; _-_)
open import Data.Integer.Properties as ℤ using ()
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base using (ℕ ; zero ; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; _≢_ ; cong ; cong₂)

private
  variable
    n : ℕ

infixr 4 _∷_
data V : ℕ → Set where
  leaf : ℤ → V 0
  _∷_  : V n → V n → V (suc n)

neg : V n → V n
neg (leaf x) = leaf (ℤ.- x)
neg (a ∷ b)  = neg a ∷ neg b

infixl 6 _⊖_
_⊖_ : V n → V n → V n
leaf x  ⊖ leaf y  = leaf (x ℤ.- y)
(a ∷ b) ⊖ (c ∷ d) = (a ⊖ c) ∷ (b ⊖ d)

ones : (n : ℕ) → V n
ones zero    = leaf 1ℤ
ones (suc n) = ones n ∷ ones n

neg-ones≢ones : (n : ℕ) → neg (ones n) ≢ ones n
neg-ones≢ones zero ()
neg-ones≢ones (suc n) p = neg-ones≢ones n (cong first p)
  where
  first : V (suc n) → V n
  first (x ∷ _) = x

------------------------------------------------------------------------
-- Additive identities used in the block calculations

private
  neg-sub : ∀ x y → - (x - y) ≡ (- x) - (- y)
  neg-sub = solve-∀

  interchange : ∀ a b c d → (a - b) - (c - d) ≡ (a - c) - (b - d)
  interchange = solve-∀

  restore : ∀ x y → (x - y) - (- y) ≡ x
  restore = solve-∀

  swap : ∀ x y → (- x) - y ≡ (- y) - x
  swap = solve-∀

  remove : ∀ x y → (- x) - (y - x) ≡ - y
  remove = solve-∀

  slide : ∀ a b c → (a - b) - (- c) ≡ a - (b - c)
  slide = solve-∀

neg² : (x : V n) → neg (neg x) ≡ x
neg² (leaf x) = cong leaf (ℤ.neg-involutive x)
neg² (x ∷ y)  = cong₂ _∷_ (neg² x) (neg² y)

neg-⊖ : (x y : V n) → neg (x ⊖ y) ≡ neg x ⊖ neg y
neg-⊖ (leaf x) (leaf y) = cong leaf (neg-sub x y)
neg-⊖ (a ∷ b) (c ∷ d)  = cong₂ _∷_ (neg-⊖ a c) (neg-⊖ b d)

medial : (a b c d : V n) → (a ⊖ b) ⊖ (c ⊖ d) ≡ (a ⊖ c) ⊖ (b ⊖ d)
medial (leaf a) (leaf b) (leaf c) (leaf d) =
  cong leaf (interchange a b c d)
medial (a ∷ b) (c ∷ d) (e ∷ f) (g ∷ h) =
  cong₂ _∷_ (medial a c e g) (medial b d f h)

cancel : (x y : V n) → (x ⊖ y) ⊖ neg y ≡ x
cancel (leaf x) (leaf y) = cong leaf (restore x y)
cancel (a ∷ b) (c ∷ d)  = cong₂ _∷_ (cancel a c) (cancel b d)

neg-swap : (x y : V n) → neg x ⊖ y ≡ neg y ⊖ x
neg-swap (leaf x) (leaf y) = cong leaf (swap x y)
neg-swap (a ∷ b) (c ∷ d)  = cong₂ _∷_ (neg-swap a c) (neg-swap b d)

neg-cancel : (x y : V n) → neg x ⊖ (y ⊖ x) ≡ neg y
neg-cancel (leaf x) (leaf y) = cong leaf (remove x y)
neg-cancel (a ∷ b) (c ∷ d)  = cong₂ _∷_ (neg-cancel a c) (neg-cancel b d)

slide-⊖ : (a b c : V n) → (a ⊖ b) ⊖ neg c ≡ a ⊖ (b ⊖ c)
slide-⊖ (leaf a) (leaf b) (leaf c) = cong leaf (slide a b c)
slide-⊖ (a ∷ b) (c ∷ d) (e ∷ f) =
  cong₂ _∷_ (slide-⊖ a c e) (slide-⊖ b d f)
