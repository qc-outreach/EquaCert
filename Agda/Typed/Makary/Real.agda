{-# OPTIONS --safe --without-K #-}

-- Makary, arXiv:2612.04550, Figure 1. Operator order, bottom wire 0.
module Typed.Makary.Real where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (WRel ; Word ; ε ; _•_ ; [_]ʷ ; _^_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
import Presentation.Properties as Q
import Circuit.Base
import Examples.Groups.Real-Clifford.Syntactics as Old
open Old public using (Gate ; Gen ; Circuit ; gate₀ ; gate₁ ; gate₂ ; _↥ ; _↑ ; _↓ᵏ_ ; _↧ᵏ_ ;
  neg-gate ; H-gate ; Z-gate ; CZ-gate ; neg ; H ; Z ; CZ)
open import Typed.Makary.Replay
import Examples.Groups.Real-Clifford.Engine as Letters

private variable n : ℕ

-- Only these constructors are available as nonstructural axioms.
data Rule : (m : ℕ) → WRel (Gen m) where
  axR1 : Rule n (neg • neg) (ε)
  axR2 : Rule (₁₊ n) (Z • Z) (ε)
  axR3 : Rule (₁₊ n) (H • H) (ε)
  axR4 : Rule (₁₊ n) (H • Z • H • Z • H • Z • H • Z) (neg)
  axR5 : Rule (₂₊ n) (CZ • CZ) (ε)
  axR10 : Rule (₂₊ n) (CZ • H ↑ • CZ • H ↑) (Z • H ↑ • CZ • H ↑ • CZ)
  axR11 : Rule (₂₊ n) (CZ • H • CZ • H) (Z ↑ • H • CZ • H • CZ)
  axR12 : Rule (₂₊ n) (CZ • H • H ↑ • CZ • H • H ↑ • CZ • H) (H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ)
  axRstar : Rule (₃₊ n) (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑) (H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ)
  axR16 : Rule (₃₊ n) (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ) (CZ • H • H ↑ • CZ • H ↑ • H • CZ ↑)

module L = Circuit.Base.Lift-Relation Gate Rule
module Scalar = L.Single-Scalar (λ { neg-gate neg-gate → E.refl })

R = L._VRel,_===_
infix 4 _⊢_≈_
_⊢_≈_ : (m : ℕ) → WRel (Gen m)
m ⊢ x ≈ y = P._≈_ (R m) x y

lift : ∀ {x y} → n ⊢ x ≈ y → (₁₊ n) ⊢ x ↑ ≈ y ↑
lift = L.lemma-cong↑ _ _

module K {m : ℕ} = Check (R m)
Law : ℕ → Set
Law m = K.Law {m}
open K public using (pack ; rev ; at ; valid)
module D {m : ℕ} = K.Run {m} Letters.eqL Letters.eqL-sound
open D public using (prove)

central : ℕ → Circuit n → Law n
central {n} d u = pack (Q.comm⇒pow-comm (R n) 1 d (Scalar.comm-gate₀-w neg-gate u))

-- Shift a certified equation, keeping the spelling of the global scalar.
private
  open import Data.List.Base using (map ; List)
  open import Presentation.Tactic.AssociativitySolver using (module Assoc)
  up : Gen n → Gen (₁₊ n)
  up (gate₀ h) = gate₀ h
  up g = g ↥

  widen : (xs : List (Gen n)) → (₁₊ n) ⊢ Assoc.from-list (R _) (map up xs) ≈ Assoc.from-list (R n) xs ↑
  widen [] = P.refl
  widen (gate₀ h ∷ xs) = P.cong (P.sym (P.axiom (L.ω↑=ω h))) (widen xs)
  widen (gate₁ h ∷ xs) = P.cong P.refl (widen xs)
  widen (gate₂ h ∷ xs) = P.cong P.refl (widen xs)
  widen ((g ↥) ∷ xs) = P.cong P.refl (widen xs)

rise : Law n → Law (₁₊ n)
rise (K.law x y p) = K.law (map up x) (map up y)
  (P.trans (widen x) (P.trans (lift p) (P.sym (widen y))))

R1 : Law n
R1 = pack (P.axiom (L.srel axR1))

R2 : Law (₁₊ n)
R2 = pack (P.axiom (L.srel axR2))

R3 : Law (₁₊ n)
R3 = pack (P.axiom (L.srel axR3))

R4 : Law (₁₊ n)
R4 = pack (P.axiom (L.srel axR4))

R5 : Law (₂₊ n)
R5 = pack (P.axiom (L.srel axR5))

R10 : Law (₂₊ n)
R10 = pack (P.axiom (L.srel axR10))

R11 : Law (₂₊ n)
R11 = pack (P.axiom (L.srel axR11))

R12 : Law (₂₊ n)
R12 = pack (P.axiom (L.srel axR12))

Rstar : Law (₃₊ n)
Rstar = pack (P.axiom (L.srel axRstar))

R16 : Law (₃₊ n)
R16 = pack (P.axiom (L.srel axR16))

swap-c-h2 : Law (₃₊ n)
swap-c-h2 = pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate))))

swap-c1-h : Law (₃₊ n)
swap-c1-h = pack (P.axiom (L.comm₁ H-gate (gate₂ CZ-gate)))

swap-h-c1 : Law (₃₊ n)
swap-h-c1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₂ CZ-gate))))

swap-h-h1 : Law (₂₊ n)
swap-h-h1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))

swap-h-h2 : Law (₃₊ n)
swap-h-h2 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥))))

swap-h-z1 : Law (₂₊ n)
swap-h-z1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ Z-gate))))

swap-h1-h : Law (₂₊ n)
swap-h1-h = pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))

swap-h1-h2 : Law (₃₊ n)
swap-h1-h2 = pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))))

swap-h1-z : Law (₂₊ n)
swap-h1-z = pack (P.axiom (L.comm₁ Z-gate (gate₁ H-gate)))

swap-h2-c : Law (₃₊ n)
swap-h2-c = pack (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate)))

swap-h2-h : Law (₃₊ n)
swap-h2-h = pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥)))

swap-h2-h1 : Law (₃₊ n)
swap-h2-h1 = pack (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))

swap-z-h1 : Law (₂₊ n)
swap-z-h1 = pack (P.sym (P.axiom (L.comm₁ Z-gate (gate₁ H-gate))))

swap-z1-h : Law (₂₊ n)
swap-z1-h = pack (P.axiom (L.comm₁ H-gate (gate₁ Z-gate)))
