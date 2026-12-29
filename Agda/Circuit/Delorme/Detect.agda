{-# OPTIONS --safe --cubical-compatible #-}

-- Matrix observations for the two identity tests in §3.2.4.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)

module Circuit.Delorme.Detect (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_ ; _,_)
open import Data.Sum.Base using (_⊎_ ; map)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Bool.Base using (false ; true)
open import Circuit.Semantics.Matrices S hiding (split)
import Circuit.Delorme.Evaluate A neg half π S as E
open E using (module Q)
open CommutativeSemiring S

private
  O I : B 1
  O = false ∷ []
  I = true ∷ []

module Sem (coeff : Q.Coefficients) where
  open E.Sem coeff
  open Q.Coefficients coeff renaming (phase to χ)
  module M = QS.V

  -- Scalar properties of the phase character, independent of words.
  -- For ordinary complex phases χ is injective modulo 2π, every χ(a)
  -- is nonzero, χ(π) = -1 and the only square roots of 1 are ±1.
  record Observations : Set where
    field
      faithful : ∀ {a b} → χ a ≈ χ b → a ≈θ b
      regular : ∀ a r → χ a * r ≈ 0# → r ≈ 0#
      sign : h * χ π ≈ d
      period : χ π * χ π ≈ 1#
      roots : ∀ t → χ t * χ t ≈ 1# → (t ≈θ zeroθ) ⊎ (t ≈θ π)

  H : Mat 1 1
  H = QS.image Q.H

  HH : H ≫ H ∼ δ
  HH = QS.checked Q.HH

  -- Matrices use input-first indices. A Z on the left scales a row,
  -- and a Z on the right scales a column.
  scalar : ∀ s (f : Mat 1 1) i j → (eval (P s) ≫ f) i j ≈ χ s * f i j
  scalar s f i j =
    trans (congΣ 1 (λ k → *-assoc (χ s) (δ i k) (f k j)))
      (trans (leftΣ 1 (χ s) (λ k → δ i k * f k j))
             (*-cong refl (select i (λ k → f k j))))

  row₀ : ∀ a (f : Mat 1 1) j → (eval (Z a) ≫ f) O j ≈ f O j
  row₀ a f j = trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _)

  row₁ : ∀ a (f : Mat 1 1) j → (eval (Z a) ≫ f) I j ≈ χ a * f I j
  row₁ a f j = trans (+-cong (zeroˡ _) refl) (+-identityˡ _)

  col₀ : ∀ a (f : Mat 1 1) i → (f ≫ eval (Z a)) i O ≈ f i O
  col₀ a f i = trans (+-cong refl (zeroʳ _)) (trans (+-identityʳ _) (*-identityʳ _))

  col₁ : ∀ a (f : Mat 1 1) i → (f ≫ eval (Z a)) i I ≈ f i I * χ a
  col₁ a f i = trans (+-cong (zeroʳ _) refl) (+-identityˡ _)

  -- From h²+h²=1 it follows that h+h is a left inverse of h.
  cancel-h : ∀ a → h * a ≈ h → a ≈ 1#
  cancel-h a eq =
    let inv = trans (distribʳ h h h) norm₀
    in trans (sym (*-identityˡ a)) (trans (*-cong (sym inv) refl)
       (trans (*-assoc (h + h) h a) (trans (*-cong refl eq) inv)))

  -- X(b) H = H Z(b). When X(b) has zero upper-right entry, the first
  -- row of the left side has two equal entries. Hence h = h χ(b).
  diagonal-X : ∀ b → eval (X b) O I ≈ 0# → χ b ≈ 1#
  diagonal-X b off = cancel-h (χ b)
    (trans (sym (col₁ b H O)) (trans (sym (eq O I))
       (trans (strip d) (trans (sym (strip h)) (trans (eq O O) (col₀ b H O))))))
    where
      eq : eval (X b) ≫ H ∼ H ≫ eval (Z b)
      eq = M.trans (associate H (eval (Z b) ≫ H) H)
           (M.seq (M.refl {f = H}) (M.trans (associate (eval (Z b)) H H)
                  (M.trans (M.seq (M.refl {f = eval (Z b)}) HH) (M.right-unit {f = eval (Z b)}))))
      strip : ∀ r → eval (X b) O O * h + eval (X b) O I * r ≈ eval (X b) O O * h
      strip r = trans (+-cong refl (trans (*-cong off refl) (zeroˡ r))) (+-identityʳ _)

  zero-X : ∀ b → χ b ≈ 1# → eval (X b) ∼ δ
  zero-X b e = M.trans (M.seq (M.refl {f = H}) (M.trans (M.seq z-id (M.refl {f = H}))
                            (M.left-unit {f = H}))) HH
    where
      z-id : eval (Z b) ∼ δ
      z-id (false ∷ []) (false ∷ []) = refl
      z-id (false ∷ []) (true ∷ []) = refl
      z-id (true ∷ []) (false ∷ []) = refl
      z-id (true ∷ []) (true ∷ []) = e

  detect : Observations → ∀ s a b c → zxz s a b c ≃ ε →
           (s ≈θ zeroθ) × (b ≈θ zeroθ) × ((a +θ c) ≈θ zeroθ)
  detect obs s a b c eq =
    faithful (trans es (sym trivial)) ,
    faithful (trans eb (sym trivial)) ,
    faithful (trans (addition a c) (trans eac (sym trivial)))
    where
      open Observations obs
      off : eval (X b) O I ≈ 0#
      off = regular c _ (trans (*-comm _ _)
            (trans (sym (col₁ c (eval (X b)) O))
            (trans (sym (row₀ a (eval (X b • Z c)) I))
             (regular s _ (trans (sym (scalar s (eval (Z a • X b • Z c)) O I)) (eq O I))))))

      eb : χ b ≈ 1#
      eb = diagonal-X b off

      reduced : eval (P s • Z a • Z c) ∼ δ
      reduced = M.trans (M.sym (M.seq (M.refl {f = eval (P s)}) (M.seq (M.refl {f = eval (Z a)})
           (M.trans (M.seq (zero-X b eb) (M.refl {f = eval (Z c)})) (M.left-unit {f = eval (Z c)}))))) eq

      es : χ s ≈ 1#
      es = trans (sym (*-identityʳ _))
           (trans (*-cong refl (sym (row₀ a (eval (Z c)) O)))
             (trans (sym (scalar s (eval (Z a • Z c)) O O)) (reduced O O)))

      eac : χ a * χ c ≈ 1#
      eac = trans (sym (*-identityˡ _))
            (trans (*-cong (sym es) (sym (row₁ a (eval (Z c)) I)))
              (trans (sym (scalar s (eval (Z a • Z c)) I I)) (reduced I I)))

  flip₀ : ∀ (f : Mat 1 1) j → (QS.X ≫ f) O j ≈ f I j
  flip₀ f j = trans (+-cong (zeroˡ _) (*-identityˡ _)) (+-identityˡ _)

  flip₁ : ∀ (f : Mat 1 1) j → (QS.X ≫ f) I j ≈ f O j
  flip₁ f j = trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _)

  -- H Z(π) = X H by comparing the two columns.
  pauli : Observations → eval (X π) ∼ QS.X
  pauli obs = M.trans (M.sym (associate H (eval (Z π)) H)) (M.trans (M.seq change (M.refl {f = H}))
              (M.trans (associate QS.X H H)
                 (M.trans (M.seq (M.refl {f = QS.X}) HH) (M.right-unit {f = QS.X}))))
    where
      open Observations obs
      dπ : d * χ π ≈ h
      dπ = trans (*-cong (sym sign) refl)
           (trans (*-assoc h (χ π) (χ π)) (trans (*-cong refl period) (*-identityʳ h)))

      change : H ≫ eval (Z π) ∼ QS.X ≫ H
      change (false ∷ []) (false ∷ []) = trans (col₀ π H O) (sym (flip₀ H O))
      change (false ∷ []) (true ∷ []) = trans (col₁ π H O) (trans sign (sym (flip₀ H I)))
      change (true ∷ []) (false ∷ []) = trans (col₀ π H I) (sym (flip₁ H O))
      change (true ∷ []) (true ∷ []) = trans (col₁ π H I) (trans dπ (sym (flip₁ H I)))

  -- Compare the diagonal entries of Z(t) and χ(a) X Z(t) X.
  -- They give 1 = χ(a)χ(t) and χ(t) = χ(a), respectively.
  split : Observations → ∀ a t → Z t ≃ (P a • X π • Z t • X π) →
          (a ≈θ zeroθ) × (t ≈θ zeroθ) ⊎ (a ≈θ π) × (t ≈θ π)
  split obs a t eq = map both both (Observations.roots obs t square)
    where
      pair : eval (Z t) ∼ eval (P a) ≫ QS.X ≫ eval (Z t) ≫ QS.X
      pair = M.trans eq (M.seq (M.refl {f = eval (P a)})
                 (M.seq (pauli obs) (M.seq (M.refl {f = eval (Z t)}) (pauli obs))))

      top : 1# ≈ χ a * χ t
      top = trans (pair O O) (trans (scalar a (QS.X ≫ eval (Z t) ≫ QS.X) O O)
        (*-cong refl (trans (flip₀ (eval (Z t) ≫ QS.X) O)
                     (trans (row₁ t QS.X O) (*-identityʳ _)))))

      bottom : χ t ≈ χ a
      bottom = trans (pair I I) (trans (scalar a (QS.X ≫ eval (Z t) ≫ QS.X) I I)
        (trans (*-cong refl (trans (flip₁ (eval (Z t) ≫ QS.X) I)
                                   (row₀ t QS.X I))) (*-identityʳ _)))

      square : χ t * χ t ≈ 1#
      square = trans (*-cong bottom refl) (sym top)

      both : ∀ {r} → t ≈θ r → (a ≈θ r) × (t ≈θ r)
      both p = Monoid.trans A (Observations.faithful obs (sym bottom)) p , p
