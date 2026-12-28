{-# OPTIONS --safe --cubical-compatible #-}

-- Count labels, not instances. Each of k models refutes some true
-- equation. A complete competitor needs a label that breaks each model.
-- If no label can break two models, there must be at least k labels.
module Circuit.Strategies.LowerBound where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any? ; injective⇒≤)
open import Data.Nat.Base using (ℕ ; _≤_)
open import Data.Product.Base using (∃ ; _,_ ; proj₁ ; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl)
open import Relation.Nullary using (Dec ; yes ; no ; ¬_)
import Circuit.Typed.Diagram as D
import Circuit.Semantics.Model as M
open import Circuit.Strategies.Proofs using (module Theory)
open import Circuit.Parameterised.Substitution using (Signature)

module Bound {G : Signature} {k n : ℕ} (sem : D.Rule G)
             (axioms : Fin n → D.Rule G)
             (models : Fin k → M.Model)
             (image : ∀ i {a b} → G a b → M.Model.Hom (models i) a b) where
  module I (i : Fin k) = M.Interpret (models i) G (image i)

  data Rules : D.Rule G where
    use : ∀ {a b} {f g : D.Circuit G a b} (j : Fin n) → axioms j f g → Rules f g

  data Obstruction (i : Fin k) : Set where
    witness : ∀ {a b} {f g : D.Circuit G a b} → sem f g → ¬ (I._≃_ i f g) → Obstruction i

  Valid : Fin k → Fin n → Set
  Valid i j = I.Valid i (axioms j)

  -- The decidability hypothesis concerns satisfaction of a schema in
  -- these models only. It is not a decision procedure for derivability.
  module Count (complete : Theory.Complete Rules sem)
               (obstruct : ∀ i → Obstruction i)
               (decide : ∀ i j → Dec (Valid i j)) where

    invalid? : ∀ i j → Dec (¬ (Valid i j))
    invalid? i j with decide i j
    ... | yes p = no (λ bad → bad p)
    ... | no np = yes np

    clash : ∀ i → Obstruction i → (∀ j → Valid i j) → Data.Empty.⊥
    clash i (witness eq apart) ok =
      apart (I.sound i Rules (λ { (use j p) → ok j p }) (complete eq))

    find : ∀ i → ∃ λ j → ¬ (Valid i j)
    find i with any? (invalid? i)
    ... | yes hit = hit
    ... | no miss = ⊥-elim (clash i (obstruct i) all-valid)
      where
        all-valid : ∀ j → Valid i j
        all-valid j with decide i j
        ... | yes ok = ok
        ... | no bad = ⊥-elim (miss (j , bad))

    lower-bound : (∀ i i′ j → ¬ (Valid i j) → ¬ (Valid i′ j) → i ≡ i′) → k ≤ n
    lower-bound exclusive = injective⇒≤ {f = λ i → proj₁ (find i)} inject
      where
        inject : ∀ {i i′} → proj₁ (find i) ≡ proj₁ (find i′) → i ≡ i′
        inject {i} {i′} eq with find i | find i′ | eq
        ... | j , p | .j , q | refl = exclusive i i′ j p q
