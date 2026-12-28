{-# OPTIONS --cubical-compatible --safe #-}

-- A substitution can change the parameter domain or replace a primitive
-- by an entire diagram with the same boundary.
module Circuit.Parameterised.Substitution where

open import Data.Nat.Base using (ℕ)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
import Circuit.Typed.Diagram as D

Signature : Set₁
Signature = ℕ → ℕ → Set

Sub : Signature → Signature → Set
Sub G H = ∀ {m n} → G m n → D.Circuit H m n

private variable
  G H K : Signature
  m n : ℕ

apply : Sub G H → D.Circuit G m n → D.Circuit H m n
apply σ D.id = D.id
apply σ (D.box g) = σ g
apply σ (f D.▷ g) = apply σ f D.▷ apply σ g
apply σ (f D.⊗ g) = apply σ f D.⊗ apply σ g

identity : (f : D.Circuit G m n) → apply D.box f ≡ f
identity D.id = E.refl
identity (D.box g) = E.refl
identity (f D.▷ g) = E.cong₂ D._▷_ (identity f) (identity g)
identity (f D.⊗ g) = E.cong₂ D._⊗_ (identity f) (identity g)

compose : (τ : Sub H K) (σ : Sub G H) (f : D.Circuit G m n)
        → apply τ (apply σ f) ≡ apply (λ g → apply τ (σ g)) f
compose τ σ D.id = E.refl
compose τ σ (D.box g) = E.refl
compose τ σ (f D.▷ g) = E.cong₂ D._▷_ (compose τ σ f) (compose τ σ g)
compose τ σ (f D.⊗ g) = E.cong₂ D._⊗_ (compose τ σ f) (compose τ σ g)

module Translate {G H : Signature} (R : D.Rule G) (S : D.Rule H) (σ : Sub G H) where
  module A = D.Theory G R
  open D.Theory H S

  -- This premise includes every side condition of the source rules.
  Valid : Set
  Valid = ∀ {m n} {f g : D.Circuit G m n} → R f g → apply σ f ≈ apply σ g

  derive : Valid → ∀ {f g : D.Circuit G m n}
         → f A.≈ g → apply σ f ≈ apply σ g
  derive ok (A.axiom p) = ok p
  derive ok A.refl = refl
  derive ok (A.sym p) = sym (derive ok p)
  derive ok (A.trans p q) = trans (derive ok p) (derive ok q)
  derive ok (A.seq p q) = seq (derive ok p) (derive ok q)
  derive ok (A.par p q) = par (derive ok p) (derive ok q)
  derive ok A.assoc = assoc
  derive ok A.left-unit = left-unit
  derive ok A.right-unit = right-unit
  derive ok A.tensor-id = tensor-id
  derive ok A.interchange = interchange
