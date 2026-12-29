{-# OPTIONS --safe --cubical-compatible #-}

-- A sound subset of the rules for H, phase, CX and explicit scalars.
-- The label map can encode arbitrary angles by a multiplicative character.
-- Analytic facts about that character are parameters, not axioms in Agda.
open import Algebra.Bundles using (CommutativeSemiring ; Monoid)
open import Level using (0ℓ)
module Circuit.Pilots.Qubit (S : CommutativeSemiring 0ℓ 0ℓ) (A : Monoid 0ℓ 0ℓ) where

open CommutativeSemiring S
module Angle = Monoid A
open import Data.Bool.Base using (false ; true)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using ([] ; _∷_)
open import Circuit.Semantics.Matrices S
import Circuit.Control.BlockControl S as Control
import Circuit.Typed.Diagram as D
import Circuit.Semantics.Model as M

-- h and d are normally 1/√2 and −1/√2. Only the displayed identities
-- are needed for cancellation. They need not characterize these numbers.
record Coefficients : Set where
  field
    h d : Carrier
    norm₀ : h * h + h * h ≈ 1#
    norm₁ : h * h + d * d ≈ 1#
    cross : h * h + h * d ≈ 0#
    phase : Angle.Carrier → Carrier
    trivial : phase Angle.ε ≈ 1#
    addition : ∀ a b → phase (a Angle.∙ b) ≈ phase a * phase b

data Gate : ℕ → ℕ → Set where
  H : Gate 1 1
  P : Angle.Carrier → Gate 1 1
  scalar : Angle.Carrier → Gate 0 0
  CX : Gate 2 2

module C = D Gate
open C using (box ; id ; _▷_ ; Circuit)

data Laws : C.Rule where
  HH : Laws (box H ▷ box H) id
  CXCX : Laws (box CX ▷ box CX) id
  P₀ : Laws (box (P Angle.ε)) id
  fuse : ∀ a b → Laws (box (P a) ▷ box (P b)) (box (P (a Angle.∙ b)))
  global₀ : Laws (box (scalar Angle.ε)) id
  global : ∀ a b → Laws (box (scalar a) ▷ box (scalar b)) (box (scalar (a Angle.∙ b)))

module Semantics (coeff : Coefficients) where
  open Coefficients coeff

  X : Mat 1 1
  X (false ∷ []) (false ∷ []) = 0#
  X (false ∷ []) (true  ∷ []) = 1#
  X (true  ∷ []) (false ∷ []) = 1#
  X (true  ∷ []) (true  ∷ []) = 0#

  image : ∀ {m n} → Gate m n → Mat m n
  image H (false ∷ []) _ = h
  image H (true  ∷ []) (false ∷ []) = h
  image H (true  ∷ []) (true  ∷ []) = d
  image (scalar a) [] [] = phase a
  image (P a) = Control.branch δ (image (scalar a))
  image CX = Control.branch δ X

  module I = M.Interpret model Gate image
  module T = C.Theory Laws
  module V = M.Model model

  XX : X ≫ X ∼ δ
  XX (false ∷ []) (false ∷ []) = trans (+-cong (zeroˡ _) (*-identityˡ _)) (+-identityˡ _)
  XX (true ∷ []) (true ∷ []) = trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _)
  XX (false ∷ []) (true ∷ []) = trans (+-cong (zeroˡ _) (zeroʳ _)) (+-identityʳ _)
  XX (true ∷ []) (false ∷ []) = trans (+-cong (zeroʳ _) (zeroˡ _)) (+-identityʳ _)

  checked : I.Valid Laws
  checked HH (false ∷ []) (false ∷ []) = norm₀
  checked HH (true ∷ []) (true ∷ []) = norm₁
  checked HH (false ∷ []) (true ∷ []) = cross
  checked HH (true ∷ []) (false ∷ []) = trans (+-cong refl (*-comm d h)) cross
  checked CXCX = V.trans (Control.compose δ X δ X)
    (V.trans (Control.respect V.left-unit XX) Control.idle)
  checked P₀ = V.trans (Control.respect V.refl (λ { [] [] → trivial })) Control.idle
  checked (fuse a b) = V.trans (Control.compose δ (image (scalar a)) δ (image (scalar b)))
    (Control.respect V.left-unit λ { [] [] → sym (addition a b) })
  checked global₀ [] [] = trivial
  checked (global a b) [] [] = sym (addition a b)

  sound : ∀ {m n} {f g : Circuit m n} → f T.≈ g → I.eval f ∼ I.eval g
  sound = I.sound Laws checked
