{-# OPTIONS --cubical-compatible --safe #-}

-- Diagonal operators with entries ±1, listed in basis order.
module Circuit.Control.RelativePhase where

open import Data.Product.Base using (∃ ; _,_)
open import Data.Sign.Base using (Sign ; + ; - ; _*_)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; map)
open import Relation.Binary.PropositionalEquality.Core using (_≡_ ; refl)
open import Relation.Nullary.Negation.Core using (¬_)

-- A single sign multiplies every entry, including the inactive branch.
infix 4 _∼_
_∼_ : ∀ {n} → Vec Sign n → Vec Sign n → Set
u ∼ v = ∃ λ s → map (s *_) u ≡ v

-- A controlled scalar acts as +1 on |0⟩ and as the scalar on |1⟩.
control : Vec Sign 1 → Vec Sign 2
control u = + ∷ u

same-up-to-sign : (+ ∷ []) ∼ (- ∷ [])
same-up-to-sign = - , refl

-- I and Z differ on exactly one of the two branches.
relative-phase : ¬ (control (+ ∷ []) ∼ control (- ∷ []))
relative-phase (+ , ())
relative-phase (- , ())

no-control-congruence : ¬ (∀ {u v} → u ∼ v → control u ∼ control v)
no-control-congruence congruent = relative-phase (congruent same-up-to-sign)
