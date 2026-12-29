{-# OPTIONS --safe --cubical-compatible #-}

-- Delorme, Wielding Quantum Circuits, §3.1.2. Angles are raw labels:
-- halving need not respect equality modulo a period (in particular for Rx).
open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)

module Circuit.Delorme.Language (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open Monoid A public using () renaming
  (Carrier to Angle ; ε to zeroθ ; _∙_ to _+θ_ ; _≈_ to _≈θ_)
open import Word.Base public using (Word ; [_]ʷ ; ε ; _•_)

data Gate : Set where
  phase z x rx : Angle → Gate

W = Word Gate

P Z X R : Angle → W
P a = [ phase a ]ʷ
Z a = [ z a ]ʷ
X a = [ x a ]ʷ
R a = [ rx a ]ʷ

zxz xzx : Angle → Angle → Angle → Angle → W
zxz s a b c = P s • Z a • X b • Z c
xzx s a b c = P s • X a • Z b • X c
