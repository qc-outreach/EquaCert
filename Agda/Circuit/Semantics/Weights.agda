{-# OPTIONS --cubical-compatible --safe #-}

-- An additive invariant counts gates or records a scalar independently
-- of the boundary. Commutativity is exactly what interchange needs.
module Circuit.Semantics.Weights where

open import Algebra.Bundles using (CommutativeMonoid ; CommutativeRing)
import Algebra.Properties.CommutativeSemigroup as Properties
open import Data.Bool.Base using (true)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
import Data.Empty
open import Data.Nat.Base using (ℕ)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (refl ; _≢_)
open import Circuit.Semantics.Model
import Circuit.Typed.Diagram as D

weights : CommutativeMonoid 0ℓ 0ℓ → Model
weights M = record
  { Hom = λ _ _ → A.Carrier
  ; _≈_ = A._≈_
  ; unit = A.ε
  ; _∙_ = A._∙_
  ; _⊕_ = A._∙_
  ; refl = A.refl
  ; sym = A.sym
  ; trans = A.trans
  ; seq = A.∙-cong
  ; par = A.∙-cong
  ; assoc = λ {i} {j} {k} {l} {f} {g} {h} → A.assoc f g h
  ; left-unit = λ {m} {n} {f} → A.identityˡ f
  ; right-unit = λ {m} {n} {f} → A.identityʳ f
  ; tensor-id = A.identityˡ A.ε
  ; interchange = λ {i} {j} {k} {m} {n} {p} {f} {g} {h} {t} →
                    Properties.medial A.commutativeSemigroup f g h t
  }
  where module A = CommutativeMonoid M

-- A zero-wire sign. A model distinguishing ±1 proves that dropping a
-- single sign is not a consequence of cancelling two signs.
module Signs where
  data Gate : ℕ → ℕ → Set where
    minus : Gate 0 0
  open D Gate
  data R : Rule where
    twice : R (box minus ▷ box minus) id
  open Theory R
  M = weights (CommutativeRing.+-commutativeMonoid xor-∧-commutativeRing)
  module I = Interpret M Gate (λ _ → true)
  check : I.Valid R
  check twice = Relation.Binary.PropositionalEquality.refl

  separate : I.eval (box minus) ≢ I.eval (id {0})
  separate ()

  non-derivable : box minus ≈ id → Data.Empty.⊥
  non-derivable p = separate (I.sound R check p)
