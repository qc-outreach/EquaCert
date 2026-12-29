{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Induction (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)
open import Circuit.Delorme.Step A neg half π
open import Data.Bool.Base using (Bool ; false ; true)
open import Circuit.Delorme.Base A neg half π using (module WithEuler)

open import Circuit.Delorme.Projection A neg half π using (sector ; module Project)
open import Circuit.Delorme.Expand A neg half π using (expand ; module Readback)
import Circuit.Delorme.Compress A neg half π as Compress
import Circuit.Delorme.Cancel A neg half π as Cancel
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)

-- One induction step. A derivation in the zero-control presentation
-- becomes one in the two-CX calculus, with the original presentation
-- available *only* in its lower-level blocks.
module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module B = WithEuler Euler
  module L = Layer B._≈_
  module F = Project Euler
  module E = Readback Euler
  open B using (_≈_ ; refl ; sym ; trans ; cong ; assoc ; left-unit ; right-unit ; axiom)
  private variable u v w : W

  record Inputs : Set where
    field
      projections : F.Facts
      rotations : E.Local
      inverse : ∀ w → B.Inverse w
      dual : ∀ a b c {s i j k} → Euler a b c ≡ (s , i , j , k)
           → Z a • X b • Z c ≈ xzx s i j k
      split : ∀ a t → Z t ≈ P a • X π • Z t • X π →
                (a ≈θ zeroθ) × (t ≈θ zeroθ) ⊎ (a ≈θ π) × (t ≈θ π)

  module Proof (hyp : Inputs) where
    open Inputs hyp
    module R = E.Check rotations

    toXZX : ∀ w → ∃ λ s → ∃ λ a → ∃ λ b → ∃ λ c → w ≈ xzx s a b c
    toXZX w with B.toZXZ w
    ... | p , a , b , c , reduced with Euler a b c in e
    ... | s , i , j , k = (p +θ s) , i , j , k ,
      trans reduced (trans (cong refl (dual a b c e)) (B.pair (axiom (B.p+ p s))))

    module C = Compress.Reduce _≈_ (axiom B.z₀) B.toZXZ toXZX
    module K = Cancel.Reduce _≈_

    -- In a monoid with right inverses, each right inverse is two-sided.
    other : u • v ≈ ε → v • u ≈ ε
    other {u} {v} eq with inverse v
    ... | i , vi = trans (cong refl (trans (sym right-unit)
      (trans (cong refl (sym vi)) (trans (B.pair eq) left-unit)))) vi

    cancel-left : w • u ≈ w • v → u ≈ v
    cancel-left {w = w} e with inverse w
    ... | i , wi = trans (sym left-unit) (trans (sym (B.pair (other wi)))
      (trans (cong refl e) (trans (B.pair (other wi)) left-unit)))

    cancel-right : u • w ≈ v • w → u ≈ v
    cancel-right {w = w} e with inverse w
    ... | i , wi = trans (sym right-unit)
      (trans (cong refl (sym wi)) (trans (sym assoc)
      (trans (cong e refl) (trans assoc (trans (cong refl wi) right-unit)))))

    -- Only a diagonal middle block remains, so the scalar sign test
    -- replaces the general centralizer calculation of Lemma 1.14.
    diagonal : ∀ a b t c → (b • Z t • c) ≈ ε →
             sector true (abc a b t c) ≈ ε → Z t ≈ P a • X π • Z t • X π
    diagonal a b t c low high = cancel-right {w = c}
      (cancel-left {w = b} (trans (trans low (sym high))
        (trans (B.pair (sym commute)) (trans assoc (cong refl (sym assoc))))))
      where
      commute = F.map projections (L.axiom (L.gu a b)) true

    kernel : u ≈ ε → expand u L.≈ ε
    kernel {u} e with C.compress (expand u)
    ... | a , b , t , c , reduction =
      L.trans reduction (K.cancel (axiom B.z₀) (λ q → axiom (B.zθ q))
        a b t c low (split a t (diagonal a b t c low high)))
      where
      low = trans (sym left-unit)
            (trans (sym (F.map projections reduction false)) (R.disabled u))
      high = trans (sym (F.map projections reduction true)) (trans (R.enabled u) e)

    step : u ≈ v → expand u L.≈ expand v
    step {u} {v} p with inverse v
    ... | i , vi =
      L.trans (L.sym L.right-unit)
      (L.trans (L.cong L.refl (L.sym (kernel (other vi))))
      (L.trans (L.sym L.assoc)
      (L.trans (L.cong (kernel (trans (cong p refl) vi)) L.refl) L.left-unit)))
