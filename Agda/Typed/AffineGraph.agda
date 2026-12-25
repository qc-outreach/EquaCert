{-# OPTIONS --safe #-}
-- Public statements for the graph construction of The Category CNOT,
-- Lemma C.22, for affine maps given by rows over the two-element field.
module Typed.AffineGraph where

open import Typed.CNOT.Source
open import Typed.CNOT.Graph public using (graph ; graph-ok ; solution ; module Checks)
import Typed.CNOT.Guards as G
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym ; trans)

-- A closed construction together with its all-input correctness proof.
synthesise : ∀ {n m} (rs : Vec (A n) m) →
  Σ (C.Circuit n (n + m)) (λ U → ∀ x → eval U x ≡ just (x ++ G.values n rs x))
synthesise rs = graph rs , graph-ok rs

-- Compare any source circuit to that construction using the unchanged
-- named-control proof calculus of Prop. C.26. Failure on any input rules
-- out a derivation, as the graph always succeeds.
characterise : ∀ {n m} (rs : Vec (A n) m) (U : C.Circuit n (n + m)) →
  let implements = ∀ x → eval U x ≡ just (x ++ G.values n rs x)
      derivable  = lift 0 U ≋ lift 0 (graph rs)
  in (implements → derivable) × (derivable → implements)
characterise rs U = (λ h → proj₁ eq (λ x → trans (h x) (sym (graph-ok rs x)))) ,
                    (λ p x → trans (proj₂ eq p x) (graph-ok rs x))
  where
    eq = correct U (graph rs)
