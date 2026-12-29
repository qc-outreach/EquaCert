{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Step (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

import Presentation.Base as PB
open import Word.Base using (WRel)

-- With n common controls, U acts on the target, V is U conjugated
-- by CX from the additional control, G is Z on that control.
data Letter : Set where
  plain parity : W → Letter
  guard : Angle → Letter

D = Word Letter
U V : W → D
U w = [ plain w ]ʷ
V w = [ parity w ]ʷ
G : Angle → D
G a = [ guard a ]ʷ

abc : Angle → W → Angle → W → D
abc a b t c = G a • U b • V (Z t) • U c

-- The only imported rewrites are on strictly smaller circuits.
module Layer (Lower : WRel Gate) where
  data Laws : WRel Letter where
    ucong : ∀ {a b} → Lower a b → Laws (U a) (U b)
    vcong : ∀ {a b} → Lower a b → Laws (V a) (V b)
    uunit : Laws (U ε) ε
    vunit : Laws (V ε) ε
    gunit : Laws (G zeroθ) ε
    useq : ∀ a b → Laws (U a • U b) (U (a • b))
    vseq : ∀ a b → Laws (V a • V b) (V (a • b))
    gseq : ∀ a b → Laws (G a • G b) (G (a +θ b))
    gu : ∀ a b → Laws (U b • G a) (G a • U b)
    gv : ∀ a b → Laws (V b • G a) (G a • V b)
    vp : ∀ a → Laws (V (P a)) (U (P a))
    vx : ∀ a → Laws (V (X a)) (U (X a))
    zz : ∀ a b → Laws (V (Z a) • U (Z b)) (U (Z b) • V (Z a))
    pz : ∀ a b → Laws (V (Z a) • U (P b)) (U (P b) • V (Z a))
    gperiod : ∀ {a b} → a ≈θ b → Laws (G a) (G b)
    -- Eq. (42) at π, using periodicity. The phase on the control is essential.
    sign : Laws (G π • V (Z π)) (U (Z π))

  open PB Laws public using (_≈_ ; refl ; sym ; trans ; cong ; axiom ; assoc ; left-unit ; right-unit)
