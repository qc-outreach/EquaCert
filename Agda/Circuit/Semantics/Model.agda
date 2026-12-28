{-# OPTIONS --cubical-compatible --safe #-}

-- A model supplies a notion of equality that survives both kinds of
-- composition. The obligations are independent of any gate alphabet.
module Circuit.Semantics.Model where

open import Data.Nat.Base using (ℕ ; _+_)
import Circuit.Typed.Diagram as D

private variable
  i j k l m n p q : ℕ

record Model : Set₁ where
  infix 4 _≈_
  infixr 6 _∙_
  infixr 7 _⊕_
  field
    Hom  : ℕ → ℕ → Set
    _≈_  : Hom m n → Hom m n → Set
    unit : Hom n n
    _∙_  : Hom m n → Hom n p → Hom m p
    _⊕_  : Hom m n → Hom p q → Hom (m + p) (n + q)

    refl  : ∀ {f : Hom m n} → f ≈ f
    sym   : ∀ {f g : Hom m n} → f ≈ g → g ≈ f
    trans : ∀ {f g h : Hom m n} → f ≈ g → g ≈ h → f ≈ h
    seq : ∀ {f g : Hom m n} {h k : Hom n p}
        → f ≈ g → h ≈ k → f ∙ h ≈ g ∙ k
    par : ∀ {f g : Hom m n} {h k : Hom p q}
        → f ≈ g → h ≈ k → f ⊕ h ≈ g ⊕ k
    assoc : ∀ {f : Hom i j} {g : Hom j k} {h : Hom k l}
          → (f ∙ g) ∙ h ≈ f ∙ (g ∙ h)
    left-unit  : ∀ {f : Hom m n} → unit ∙ f ≈ f
    right-unit : ∀ {f : Hom m n} → f ∙ unit ≈ f
    tensor-id : unit {m} ⊕ unit {n} ≈ unit
    interchange : ∀ {f : Hom i j} {g : Hom j k}
                    {h : Hom m n} {t : Hom n p}
                → (f ∙ g) ⊕ (h ∙ t) ≈ (f ⊕ h) ∙ (g ⊕ t)

module Interpret (M : Model) (Gate : ℕ → ℕ → Set)
                 (image : ∀ {m n} → Gate m n → Model.Hom M m n) where
  open Model M
  open D Gate using (Circuit ; Rule ; id ; box ; _▷_ ; _⊗_)

  eval : Circuit m n → Hom m n
  eval id = unit
  eval (box g) = image g
  eval (f ▷ g) = eval f ∙ eval g
  eval (f ⊗ g) = eval f ⊕ eval g

  infix 4 _≃_
  _≃_ : Rule
  f ≃ g = eval f ≈ eval g

  Valid : Rule → Set
  Valid R = ∀ {m n} {f g : Circuit m n} → R f g → f ≃ g

  module Check (R : Rule) (ok : Valid R) where
    module T = D.Theory Gate R

    sound : ∀ {f g : Circuit m n} → f T.≈ g → f ≃ g
    sound (T.axiom p) = ok p
    sound T.refl = refl
    sound (T.sym p) = sym (sound p)
    sound (T.trans p q) = trans (sound p) (sound q)
    sound (T.seq p q) = seq (sound p) (sound q)
    sound (T.par p q) = par (sound p) (sound q)
    sound T.assoc = assoc
    sound T.left-unit = left-unit
    sound T.right-unit = right-unit
    sound T.tensor-id = tensor-id
    sound T.interchange = interchange

  open Check public using (sound)
