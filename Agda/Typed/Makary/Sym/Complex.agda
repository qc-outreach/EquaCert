{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1 (Figures 1 and 5). We use diagram order,
-- bottom wire 0, and a primitive CZ with ordered endpoints.
module Typed.Makary.Sym.Complex where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
open import Data.Unit using (tt)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (WRel ; Word ; ε ; _•_ ; [_]ʷ)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
import Presentation.Properties as Q
open import Typed.Makary.Complex public using (Gate ; ω-gate ; H-gate ; S-gate ; CZ-gate)
open import Examples.Independence.Prop Gate public

private variable n : ℕ

pattern o = gate₀ ⌈ ω-gate ⌉
pattern h = gate₁ ⌈ H-gate ⌉
pattern b = gate₁ ⌈ S-gate ⌉
pattern cz = gate₂ ⌈ CZ-gate ⌉
pattern t = gate₂ swap

ω : Circuit n
ω = [ o ]ʷ

H S : Circuit (₁₊ n)
H = [ h ]ʷ
S = [ b ]ʷ

CZ : Circuit (₂₊ n)
CZ = [ cz ]ʷ

-- These are all the nonstructural axioms.
data Rule : (m : ℕ) → CRel m where
  axC1 : Rule 0 (ω • ω • ω • ω • ω • ω • ω • ω) (ε)
  axC2 : Rule 1 (H • H) (ε)
  axC3 : Rule 1 (S • S • S • S) (ε)
  axC4 : Rule 1 (S • H • S • H • S • H) (ω)
  axB0 : Rule 2 (H ↑ • H • CZ • H ↑ • H • CZ • H ↑ • H) (σ • CZ)
  axBC : Rule 2 (CZ • H ↑ • S ↑ • S ↑ • S ↑ • CZ • H ↑ • CZ) (S • S ↑ • H ↑ • S ↑ • ω • ω • ω • ω • ω • ω • ω)
  axC14 : Rule 3 (CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ) (ε)

open Lift-To-Prop Rule public
import Examples.Independence.Reasoning Gate as Reason
open Reason.Theory Rule public using (lift ; ax-at)

open import Data.Bool.Base using (Bool ; true ; false)
private
  variable
    k : ℕ

  gate-eq : Gate k → Gate k → Bool
  gate-eq ω-gate  ω-gate  = true
  gate-eq H-gate  H-gate  = true
  gate-eq H-gate  S-gate  = false
  gate-eq S-gate  H-gate  = false
  gate-eq S-gate  S-gate  = true
  gate-eq CZ-gate CZ-gate = true

  gate-eq-sound : (a b : Gate k) → gate-eq a b E.≡ true → a E.≡ b
  gate-eq-sound ω-gate  ω-gate  _ = E.refl
  gate-eq-sound H-gate  H-gate  _ = E.refl
  gate-eq-sound S-gate  S-gate  _ = E.refl
  gate-eq-sound CZ-gate CZ-gate _ = E.refl
  gate-eq-sound H-gate  S-gate  ()
  gate-eq-sound S-gate  H-gate  ()

  code : Gate k → ℕ
  code ω-gate  = 0
  code H-gate  = 0
  code S-gate  = 1
  code CZ-gate = 0

  one : (h h' : Gate 0) → h E.≡ h'
  one ω-gate ω-gate = E.refl

open import Examples.Independence.Engine Gate gate-eq gate-eq-sound code one public
open Kit Rule public

C1 : Eqn n
C1 {n} = eqnʷ (o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ([]) (ax-at axC1 {tt} n) E.refl E.refl

C2 : Eqn (₁₊ n)
C2 {n} = eqnʷ (h ∷ h ∷ []) ([]) (ax-at axC2 {tt} n) E.refl E.refl

C3 : Eqn (₁₊ n)
C3 {n} = eqnʷ (b ∷ b ∷ b ∷ b ∷ []) ([]) (ax-at axC3 {tt} n) E.refl E.refl

C4 : Eqn (₁₊ n)
C4 {n} = eqnʷ (b ∷ h ∷ b ∷ h ∷ b ∷ h ∷ []) (o ∷ []) (ax-at axC4 {tt} n) E.refl E.refl

B0 : Eqn (₂₊ n)
B0 {n} = eqnʷ (h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ []) (t ∷ cz ∷ []) (ax-at axB0 {tt} n) E.refl E.refl

BC : Eqn (₂₊ n)
BC {n} = eqnʷ (cz ∷ h ↥ ∷ b ↥ ∷ b ↥ ∷ b ↥ ∷ cz ∷ h ↥ ∷ cz ∷ []) (b ∷ b ↥ ∷ h ↥ ∷ b ↥ ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) (ax-at axBC {tt} n) E.refl E.refl

C14 : Eqn (₃₊ n)
C14 {n} = eqnʷ (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ []) ([]) (ax-at axC14 {tt} n) E.refl E.refl

tt₀ : Eqn (₂₊ n)
tt₀ {n} = eqnʷ (t ∷ t ∷ []) ([]) (sym-rule (σ-inv)) E.refl E.refl

ht : Eqn (₂₊ n)
ht {n} = eqnʷ (h ∷ t ∷ []) (t ∷ h ↥ ∷ []) (sym-rule (σ-nat₁ ⌈ H-gate ⌉)) E.refl E.refl

bt : Eqn (₂₊ n)
bt {n} = eqnʷ (b ∷ t ∷ []) (t ∷ b ↥ ∷ []) (sym-rule (σ-nat₁ ⌈ S-gate ⌉)) E.refl E.refl

ct₃ : Eqn (₃₊ n)
ct₃ {n} = eqnʷ (cz ∷ t ↥ ∷ t ∷ []) (t ↥ ∷ t ∷ cz ↥ ∷ []) (sym-rule (σ-nat₂ ⌈ CZ-gate ⌉)) E.refl E.refl

tt₃ : Eqn (₃₊ n)
tt₃ {n} = eqnʷ (t ∷ t ↥ ∷ t ∷ []) (t ↥ ∷ t ∷ t ↥ ∷ []) (sym-rule (σ-nat₂ swap)) E.refl E.refl
