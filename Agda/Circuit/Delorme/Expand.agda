{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Expand (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)
open import Circuit.Delorme.Step A neg half π
open import Data.Bool.Base using (Bool ; false ; true)
open import Circuit.Delorme.Base A neg half π using (module WithEuler)

-- A new control is expanded into a word at the preceding width, plus
-- phases on the new guard and CX conjugation. No congruence rule for
-- control occurs in this construction. See (42), (43), (49), Lemma 3.30.
tz : Angle → D
tz a = G (half a) • U (Z (half a)) • V (Z (neg (half a)))

-- Conjugate the two opposite X half-turns by controlled Z(π).
tx : Angle → D
tx a = G (half a) • U (X (half a)) • tz π • U (X (neg (half a))) • tz π

expand : W → D
expand ε = ε
expand [ phase a ]ʷ = G a
expand [ z a ]ʷ = tz a
expand [ x a ]ʷ = tx a
expand [ rx a ]ʷ = G (neg (half a)) • tx a
expand (u • v) = expand u • expand v

open import Circuit.Delorme.Projection A neg half π using (sector)
module Readback (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module B = WithEuler Euler
  open B using (_≈_ ; refl ; sym ; trans ; cong ; axiom ; assoc ; left-unit ; right-unit)
  -- All four arithmetic/rotation inputs are one-qubit facts.
  record Local : Set where
    field
      inverseʳ : ∀ a → (a +θ neg a) ≈θ zeroθ
      double : ∀ a → (half a +θ half a) ≈θ a
      oppositeZ : ∀ t → (X π • Z (neg t) • X π) ≈ (P (neg t) • Z t)
      oppositeX : ∀ t → (Z π • X (neg t) • Z π) ≈ (P (neg t) • X t)

  module Check (laws : Local) where
    open Local laws
    -- The diagonal half-angle factors have identical cancellation
    -- patterns in the X and Z bases.
    factor : ∀ (f : Angle → Gate)
           → (∀ a b → [ f a ]ʷ • [ f b ]ʷ ≈ [ f (a +θ b) ]ʷ)
           → (∀ {a b} → a ≈θ b → [ f a ]ʷ ≈ [ f b ]ʷ)
           → ∀ a → P (half a) • [ f (half a) ]ʷ • P (neg (half a)) • [ f (half a) ]ʷ ≈ [ f a ]ʷ
    factor f fuse rename a =
      trans (cong refl (B.pass (f t) (neg t)))
        (trans (B.pair cancel)
        (trans left-unit (trans (fuse t t) (rename (double a)))))
      where
      t = half a
      cancel = trans (axiom (B.p+ t (neg t)))
                 (trans (axiom (B.pθ (inverseʳ t))) (axiom B.p₀))

    z-on : ∀ a → sector true (tz a) ≈ Z a
    z-on a = trans (cong refl (cong refl (oppositeZ (half a))))
                   (factor z (λ i j → axiom (B.z+ i j)) (λ e → axiom (B.zθ e)) a)

    z-off : ∀ a → sector false (tz a) ≈ ε
    z-off a = trans left-unit (trans (axiom (B.z+ _ _))
                (trans (axiom (B.zθ (inverseʳ (half a)))) (axiom B.z₀)))

    x-on : ∀ a → sector true (tx a) ≈ X a
    x-on a = trans (cong refl (cong refl
      (trans (cong (z-on π) (cong refl (z-on π))) (oppositeX (half a)))))
      (factor x (λ i j → axiom (B.x+ i j)) (λ e → axiom (B.xθ e)) a)

    x-off : ∀ a → sector false (tx a) ≈ ε
    x-off a = trans left-unit (trans (cong refl
      (trans (cong (z-off π) (cong refl (z-off π))) (trans left-unit right-unit)))
      (trans (axiom (B.x+ _ _))
        (trans (axiom (B.xθ (inverseʳ (half a)))) (axiom B.x₀))))

    disabled : ∀ w → sector false (expand w) ≈ ε
    disabled ε = refl
    disabled [ phase a ]ʷ = refl
    disabled [ z a ]ʷ = z-off a
    disabled [ x a ]ʷ = x-off a
    disabled [ rx a ]ʷ = trans left-unit (x-off a)
    disabled (u • v) = trans (cong (disabled u) (disabled v)) left-unit

    enabled : ∀ w → sector true (expand w) ≈ w
    enabled ε = refl
    enabled [ phase a ]ʷ = refl
    enabled [ z a ]ʷ = z-on a
    enabled [ x a ]ʷ = x-on a
    enabled [ rx a ]ʷ = trans (cong refl (x-on a)) (sym (axiom (B.expand a)))
    enabled (u • v) = cong (enabled u) (enabled v)
