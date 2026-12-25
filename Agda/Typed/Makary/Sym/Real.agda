{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1 (Figures 1 and 5). We use diagram order,
-- bottom wire 0, and a primitive CZ with ordered endpoints.
module Typed.Makary.Sym.Real where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
open import Data.Unit using (tt)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (WRel ; Word ; ε ; _•_ ; [_]ʷ)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
import Presentation.Properties as Q
open import Typed.Makary.Real public using (Gate ; neg-gate ; H-gate ; Z-gate ; CZ-gate)
open import Examples.Independence.Prop Gate public

private variable n : ℕ

pattern o = gate₀ ⌈ neg-gate ⌉
pattern h = gate₁ ⌈ H-gate ⌉
pattern b = gate₁ ⌈ Z-gate ⌉
pattern cz = gate₂ ⌈ CZ-gate ⌉
pattern t = gate₂ swap

neg : Circuit n
neg = [ o ]ʷ

H Z : Circuit (₁₊ n)
H = [ h ]ʷ
Z = [ b ]ʷ

CZ : Circuit (₂₊ n)
CZ = [ cz ]ʷ

-- These are all the nonstructural axioms.
data Rule : (m : ℕ) → CRel m where
  axR1 : Rule 0 (neg • neg) (ε)
  axR3 : Rule 1 (H • H) (ε)
  axR2 : Rule 1 (Z • Z) (ε)
  axR4 : Rule 1 (Z • H • Z • H • Z • H • Z • H) (neg)
  axB0 : Rule 2 (H ↑ • H • CZ • H ↑ • H • CZ • H ↑ • H) (σ • CZ)
  axBR : Rule 2 (H ↑ • CZ • H ↑ • CZ • H ↑ • CZ • H ↑ • CZ) (Z)
  axRstar : Rule 3 (CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑) (CZ • H ↑ ↑ • H ↑ • H • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑)

open Lift-To-Prop Rule public
import Examples.Independence.Reasoning Gate as Reason
open Reason.Theory Rule public using (lift ; ax-at)

open import Data.Bool.Base using (Bool ; true ; false)
private
  variable
    k : ℕ

  gate-eq : Gate k → Gate k → Bool
  gate-eq neg-gate  neg-gate  = true
  gate-eq H-gate  H-gate  = true
  gate-eq H-gate  Z-gate  = false
  gate-eq Z-gate  H-gate  = false
  gate-eq Z-gate  Z-gate  = true
  gate-eq CZ-gate CZ-gate = true

  gate-eq-sound : (a b : Gate k) → gate-eq a b E.≡ true → a E.≡ b
  gate-eq-sound neg-gate  neg-gate  _ = E.refl
  gate-eq-sound H-gate  H-gate  _ = E.refl
  gate-eq-sound Z-gate  Z-gate  _ = E.refl
  gate-eq-sound CZ-gate CZ-gate _ = E.refl
  gate-eq-sound H-gate  Z-gate  ()
  gate-eq-sound Z-gate  H-gate  ()

  code : Gate k → ℕ
  code neg-gate  = 0
  code H-gate  = 0
  code Z-gate  = 1
  code CZ-gate = 0

  one : (h h' : Gate 0) → h E.≡ h'
  one neg-gate neg-gate = E.refl

open import Examples.Independence.Engine Gate gate-eq gate-eq-sound code one public
open Kit Rule public

R1 : Eqn n
R1 {n} = eqnʷ (o ∷ o ∷ []) ([]) (ax-at axR1 {tt} n) E.refl E.refl

R3 : Eqn (₁₊ n)
R3 {n} = eqnʷ (h ∷ h ∷ []) ([]) (ax-at axR3 {tt} n) E.refl E.refl

R2 : Eqn (₁₊ n)
R2 {n} = eqnʷ (b ∷ b ∷ []) ([]) (ax-at axR2 {tt} n) E.refl E.refl

R4 : Eqn (₁₊ n)
R4 {n} = eqnʷ (b ∷ h ∷ b ∷ h ∷ b ∷ h ∷ b ∷ h ∷ []) (o ∷ []) (ax-at axR4 {tt} n) E.refl E.refl

B0 : Eqn (₂₊ n)
B0 {n} = eqnʷ (h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ []) (t ∷ cz ∷ []) (ax-at axB0 {tt} n) E.refl E.refl

BR : Eqn (₂₊ n)
BR {n} = eqnʷ (h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ []) (b ∷ []) (ax-at axBR {tt} n) E.refl E.refl

Rstar : Eqn (₃₊ n)
Rstar {n} = eqnʷ (cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ []) (cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ []) (ax-at axRstar {tt} n) E.refl E.refl

tt₀ : Eqn (₂₊ n)
tt₀ {n} = eqnʷ (t ∷ t ∷ []) ([]) (sym-rule (σ-inv)) E.refl E.refl

ht : Eqn (₂₊ n)
ht {n} = eqnʷ (h ∷ t ∷ []) (t ∷ h ↥ ∷ []) (sym-rule (σ-nat₁ ⌈ H-gate ⌉)) E.refl E.refl

bt : Eqn (₂₊ n)
bt {n} = eqnʷ (b ∷ t ∷ []) (t ∷ b ↥ ∷ []) (sym-rule (σ-nat₁ ⌈ Z-gate ⌉)) E.refl E.refl

ct₃ : Eqn (₃₊ n)
ct₃ {n} = eqnʷ (cz ∷ t ↥ ∷ t ∷ []) (t ↥ ∷ t ∷ cz ↥ ∷ []) (sym-rule (σ-nat₂ ⌈ CZ-gate ⌉)) E.refl E.refl

tt₃ : Eqn (₃₊ n)
tt₃ {n} = eqnʷ (t ∷ t ↥ ∷ t ∷ []) (t ↥ ∷ t ∷ t ↥ ∷ []) (sym-rule (σ-nat₂ swap)) E.refl E.refl
