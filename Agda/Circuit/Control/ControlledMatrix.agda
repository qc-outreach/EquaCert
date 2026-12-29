{-# OPTIONS --safe --cubical-compatible #-}

-- Iterated positive control on exact matrices. A zero control bit selects
-- identity. Reading the all-ones block recovers the *entire* target,
-- including its phase. No unitarity or division is needed.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Control.ControlledMatrix (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Vec.Base using (_∷_)
open import Circuit.Semantics.Matrices S
import Circuit.Control.BlockControl S as Block
open import Circuit.Semantics.Model using (Model)
private module M = Model model

-- Index by the target and total widths. This avoids transports between
-- n + 1 and suc n in uses with a symbolic number n of controls.
data Stack (m : ℕ) : ℕ → Set where
  bare : Stack m m
  guard : ∀ {k} → Stack m k → Stack m (suc k)

controls : ∀ n m → Stack m (n + m)
controls 0 m = bare
controls (suc n) m = guard (controls n m)

private variable
  m k : ℕ

apply : Stack m k → Mat m m → Mat k k
apply bare f = f
apply (guard s) f = Block.branch δ (apply s f)

respect : (s : Stack m k) {f g : Mat m m} → f ∼ g → apply s f ∼ apply s g
respect bare eq = eq
respect (guard s) eq = Block.respect M.refl (respect s eq)

faithful : (s : Stack m k) {f g : Mat m m} → apply s f ∼ apply s g → f ∼ g
faithful bare eq = eq
faithful (guard s) {f} {g} eq =
  faithful s {f} {g} (λ x y → eq (true ∷ x) (true ∷ y))

unit : (s : Stack m k) → apply s δ ∼ δ
unit bare = M.refl
unit (guard s) = M.trans (Block.respect M.refl (unit s)) Block.idle

serial : (s : Stack m k) (f g : Mat m m) → apply s f ≫ apply s g ∼ apply s (f ≫ g)
serial bare f g = M.refl
serial (guard s) f g =
  M.trans (Block.compose δ (apply s f) δ (apply s g))
          (Block.respect M.left-unit (serial s f g))

-- One target, any number of shared positive controls (Delorme §3.2.4).
single : ∀ n → Stack 1 (suc n)
single 0 = bare
single (suc n) = guard (single n)

lift : ∀ n → Mat 1 1 → Mat (suc n) (suc n)
lift n = apply (single n)

preserve : ∀ n {f g} → f ∼ g → lift n f ∼ lift n g
preserve n = respect (single n)

reflect : ∀ n {f g} → lift n f ∼ lift n g → f ∼ g
reflect n = faithful (single n)

idle : ∀ n → lift n δ ∼ δ
idle n = unit (single n)

compose : ∀ n f g → lift n f ≫ lift n g ∼ lift n (f ≫ g)
compose n = serial (single n)
