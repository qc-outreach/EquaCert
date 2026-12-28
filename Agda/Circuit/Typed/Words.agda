{-# OPTIONS --cubical-compatible --safe #-}

-- Interpret a monoid presentation inside any hom-set of endomorphisms.
-- To move a derivation, transport only its axioms.
open import Data.Nat.Base using (ℕ)
module Circuit.Typed.Words (Gate : ℕ → ℕ → Set) where

open import Circuit.Typed.Diagram Gate
open import Word.Base using (Word ; WRel ; [_]ʷ ; ε ; _•_)
import Presentation.Base as P
import Circuit.Nary.Arity

module Interpret {X : Set} {n : ℕ} (image : X → Circuit n n) where
  read : Word X → Circuit n n
  read [ x ]ʷ = image x
  read ε = id
  read (u • v) = read u ▷ read v

  module Transfer (Γ : WRel X) (R : Rule) where
    open Theory R

    derive : (∀ {u v} → Γ u v → read u ≈ read v)
           → ∀ {u v} → P._≈_ Γ u v → read u ≈ read v
    derive law (P.axiom p) = law p
    derive law P.refl = refl
    derive law (P.sym p) = sym (derive law p)
    derive law (P.trans p q) = trans (derive law p) (derive law q)
    derive law (P.cong p q) = seq (derive law p) (derive law q)
    derive law P.assoc = assoc
    derive law P.left-unit = left-unit
    derive law P.right-unit = right-unit

module Square {G : ℕ → Set} (embed : ∀ {n} → G n → Gate n n) where
  module A = Circuit.Nary.Arity G
  placed : ∀ {n} → A.Placed n → Circuit n n
  placed (A.start g a) = box (embed g) ⊗ id {a}
  placed (A.shift x) = id {1} ⊗ placed x

  fromWord : ∀ {n} → A.Circuit n → Circuit n n
  fromWord = Interpret.read placed
