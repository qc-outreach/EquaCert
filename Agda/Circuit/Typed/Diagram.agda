{-# OPTIONS --cubical-compatible --safe #-}

-- Widths are checked by Agda. Composition runs from left to right.
-- Tensor is binary. Regrouping blocks of symbolic widths requires an
-- explicit transport. No exchange, discard or control law is implicit.
open import Data.Nat.Base using (ℕ ; _+_)
module Circuit.Typed.Diagram (Gate : ℕ → ℕ → Set) where

private variable
  i j k l m n p q r : ℕ

infixr 6 _▷_
infixr 7 _⊗_
data Circuit : ℕ → ℕ → Set where
  id  : Circuit n n
  box : Gate m n → Circuit m n
  _▷_ : Circuit m n → Circuit n p → Circuit m p
  _⊗_ : Circuit m n → Circuit p q → Circuit (m + p) (n + q)

Rule : Set₁
Rule = ∀ {m n} → Circuit m n → Circuit m n → Set

module Theory (R : Rule) where
  infix 4 _≈_
  data _≈_ : Rule where
    axiom : ∀ {f g : Circuit m n} → R f g → f ≈ g
    refl  : ∀ {f : Circuit m n} → f ≈ f
    sym   : ∀ {f g : Circuit m n} → f ≈ g → g ≈ f
    trans : ∀ {f g h : Circuit m n} → f ≈ g → g ≈ h → f ≈ h
    seq : ∀ {f g : Circuit m n} {h k : Circuit n p}
        → f ≈ g → h ≈ k → f ▷ h ≈ g ▷ k
    par : ∀ {f g : Circuit m n} {h k : Circuit p q}
        → f ≈ g → h ≈ k → f ⊗ h ≈ g ⊗ k
    assoc : ∀ {f : Circuit i j} {g : Circuit j k} {h : Circuit k l}
          → (f ▷ g) ▷ h ≈ f ▷ (g ▷ h)
    left-unit  : ∀ {f : Circuit m n} → id ▷ f ≈ f
    right-unit : ∀ {f : Circuit m n} → f ▷ id ≈ f
    tensor-id : id {m} ⊗ id {n} ≈ id
    interchange : ∀ {f : Circuit i j} {g : Circuit j k}
                    {h : Circuit m n} {t : Circuit n p}
                → (f ▷ g) ⊗ (h ▷ t) ≈ (f ⊗ h) ▷ (g ⊗ t)

  -- Derived, so clients need no separate axioms for idle margins.
  commute : (f : Circuit m n) (g : Circuit p q)
          → (f ⊗ id) ▷ (id ⊗ g) ≈ (id ⊗ g) ▷ (f ⊗ id)
  commute f g = trans (sym interchange)
                (trans (par (trans right-unit (sym left-unit))
                            (trans left-unit (sym right-unit))) interchange)

  context : ∀ {f g : Circuit m n} → f ≈ g → (a : Circuit i m) (b : Circuit n j)
          → a ▷ f ▷ b ≈ a ▷ g ▷ b
  context p a b = seq refl (seq p refl)

  pad : ∀ {f g : Circuit m n} → f ≈ g → (b a : ℕ)
      → id {b} ⊗ (f ⊗ id {a}) ≈ id {b} ⊗ (g ⊗ id {a})
  pad p b a = par refl (par p refl)
