{-# OPTIONS --safe --cubical-compatible #-}

-- Interpret a Delorme step by ordinary typed circuits. The extra control
-- is the first wire, followed by the n shared controls and the target.
open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Bridge (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π
open import Data.Nat.Base using (ℕ ; suc)
open import Word.Base using (WRel)
import Circuit.Typed.Diagram as Diagram
import Circuit.Typed.Words as Words

-- Keep decoding independent of the chosen proof rules. All theories
-- therefore interpret a given word as the very same circuit.
module Decode
    (GateFamily : ℕ → ℕ → Set)
    (n : ℕ)
    (lower : W → Diagram.Circuit GateFamily (suc n) (suc n))
    (cx : Diagram.Circuit GateFamily (suc (suc n)) (suc (suc n)))
    (guardZ : Angle → Diagram.Circuit GateFamily (suc (suc n)) (suc (suc n))) where
  open Diagram GateFamily

  whole = Circuit (suc (suc n)) (suc (suc n))

  embed : W → whole
  embed w = id {1} ⊗ lower w

  private
    image : Letter → whole
    image (plain w) = embed w
    image (parity w) = cx ▷ embed w ▷ cx
    image (guard a) = guardZ a

  module I = Words.Interpret GateFamily image
  read : D → whole
  read = I.read

module Interpret
    (GateFamily : ℕ → ℕ → Set) (Rules : Diagram.Rule GateFamily)
    (n : ℕ)
    (lower : W → Diagram.Circuit GateFamily (suc n) (suc n))
    (cx : Diagram.Circuit GateFamily (suc (suc n)) (suc (suc n)))
    (guardZ : Angle → Diagram.Circuit GateFamily (suc (suc n)) (suc (suc n))) where
  open Diagram GateFamily
  open Theory Rules

  open Decode GateFamily n lower cx guardZ using (whole ; embed)
  open Decode GateFamily n lower cx guardZ public using (read ; module I)

  -- A client supplies concrete circuit derivations for these obligations.
  -- No completeness premise at the larger width is required.
  record Obligations : Set where
    field
      lower-unit : lower ε ≈ id
      lower-seq : ∀ a b → lower (a • b) ≈ lower a ▷ lower b
      cx² : cx ▷ cx ≈ id
      gunit : guardZ zeroθ ≈ id
      gseq : ∀ a b → guardZ a ▷ guardZ b ≈ guardZ (a +θ b)
      gu : ∀ a b → read (U b • G a) ≈ read (G a • U b)
      gv : ∀ a b → read (V b • G a) ≈ read (G a • V b)
      vp : ∀ a → read (V (P a)) ≈ read (U (P a))
      vx : ∀ a → read (V (X a)) ≈ read (U (X a))
      zz : ∀ a b → read (V (Z a) • U (Z b)) ≈ read (U (Z b) • V (Z a))
      pz : ∀ a b → read (V (Z a) • U (P b)) ≈ read (U (P b) • V (Z a))
      gperiod : ∀ {a b} → a ≈θ b → guardZ a ≈ guardZ b
      sign : read (G π • V (Z π)) ≈ read (U (Z π))

  transfer : ∀ {Lower : WRel Gate} → Obligations
           → (∀ {a b} → Lower a b → lower a ≈ lower b)
           → ∀ {u v} → Layer._≈_ Lower u v → read u ≈ read v
  transfer {Lower} laws ih = I.Transfer.derive L.Laws Rules valid
    where
    module L = Layer Lower
    open Obligations laws

    unit : embed ε ≈ id
    unit = trans (par refl lower-unit) tensor-id

    fuse : ∀ a b → embed a ▷ embed b ≈ embed (a • b)
    fuse a b = trans (sym interchange) (par left-unit (sym (lower-seq a b)))

    -- The two internal CX gates in a product of conjugates cancel.
    remove : ∀ (f : whole) → cx ▷ cx ▷ f ≈ f
    remove f = trans (sym assoc) (trans (seq cx² refl) left-unit)

    valid : ∀ {u v} → L.Laws u v → read u ≈ read v
    valid (L.ucong p) = par refl (ih p)
    valid (L.vcong p) = seq refl (seq (par refl (ih p)) refl)
    valid L.uunit = unit
    valid L.vunit = trans (seq refl (trans (seq unit refl) left-unit)) cx²
    valid L.gunit = gunit
    valid (L.useq a b) = fuse a b
    valid (L.vseq a b) =
      trans assoc (seq refl
        (trans assoc (trans (seq refl (remove (embed b ▷ cx)))
          (trans (sym assoc) (seq (fuse a b) refl)))))
    valid (L.gseq a b) = gseq a b
    valid (L.gu a b) = gu a b
    valid (L.gv a b) = gv a b
    valid (L.vp a) = vp a
    valid (L.vx a) = vx a
    valid (L.zz a b) = zz a b
    valid (L.pz a b) = pz a b
    valid (L.gperiod p) = gperiod p
    valid L.sign = sign
