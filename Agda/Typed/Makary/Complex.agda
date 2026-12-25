{-# OPTIONS --safe --without-K #-}

-- Makary, arXiv:2612.04550, Figure 1. Operator order, bottom wire 0.
module Typed.Makary.Complex where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (WRel ; Word ; ε ; _•_ ; [_]ʷ ; _^_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
import Presentation.Properties as Q
import Circuit.Base
import Examples.Groups.Qubit-Clifford.Syntactics as Old
open Old public using (Gate ; Gen ; Circuit ; gate₀ ; gate₁ ; gate₂ ; _↥ ; _↑ ; _↓ᵏ_ ; _↧ᵏ_ ;
  ω-gate ; H-gate ; S-gate ; CZ-gate ; ω ; H ; S ; CZ)
open import Typed.Makary.Replay
import Examples.Groups.Qubit-Clifford.Engine as Letters

private variable n : ℕ

-- Only these constructors are available as nonstructural axioms.
data Rule : (m : ℕ) → WRel (Gen m) where
  axC1 : Rule n (ω • ω • ω • ω • ω • ω • ω • ω) (ε)
  axC2 : Rule (₁₊ n) (H • H) (ε)
  axC3 : Rule (₁₊ n) (S • S • S • S) (ε)
  axC4 : Rule (₁₊ n) (H • S • H • S • H • S) (ω)
  axC5 : Rule (₂₊ n) (CZ • CZ) (ε)
  axC10 : Rule (₂₊ n) (CZ • H ↑ • CZ) (ω • ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑)
  axC11 : Rule (₂₊ n) (CZ • H • CZ) (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • CZ • H • S)
  axC14 : Rule (₃₊ n) (CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑) (ε)

module L = Circuit.Base.Lift-Relation Gate Rule
module Scalar = L.Single-Scalar (λ { ω-gate ω-gate → E.refl })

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
central {n} d u = pack (Q.comm⇒pow-comm (R n) 1 d (Scalar.comm-gate₀-w ω-gate u))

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

C1 : Law n
C1 = pack (P.axiom (L.srel axC1))

C2 : Law (₁₊ n)
C2 = pack (P.axiom (L.srel axC2))

C3 : Law (₁₊ n)
C3 = pack (P.axiom (L.srel axC3))

C4 : Law (₁₊ n)
C4 = pack (P.axiom (L.srel axC4))

C5 : Law (₂₊ n)
C5 = pack (P.axiom (L.srel axC5))

C10 : Law (₂₊ n)
C10 = pack (P.axiom (L.srel axC10))

C11 : Law (₂₊ n)
C11 = pack (P.axiom (L.srel axC11))

C14 : Law (₃₊ n)
C14 = pack (P.axiom (L.srel axC14))

swap-c-h2 : Law (₃₊ n)
swap-c-h2 = pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate))))

swap-c-s2 : Law (₃₊ n)
swap-c-s2 = pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ S-gate))))

swap-c1-h : Law (₃₊ n)
swap-c1-h = pack (P.axiom (L.comm₁ H-gate (gate₂ CZ-gate)))

swap-c1-s : Law (₃₊ n)
swap-c1-s = pack (P.axiom (L.comm₁ S-gate (gate₂ CZ-gate)))

swap-h-c1 : Law (₃₊ n)
swap-h-c1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₂ CZ-gate))))

swap-h-h1 : Law (₂₊ n)
swap-h-h1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))

swap-h-h2 : Law (₃₊ n)
swap-h-h2 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥))))

swap-h-s1 : Law (₂₊ n)
swap-h-s1 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ S-gate))))

swap-h-s2 : Law (₃₊ n)
swap-h-s2 = pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ S-gate ↥))))

swap-h1-h : Law (₂₊ n)
swap-h1-h = pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))

swap-h1-h2 : Law (₃₊ n)
swap-h1-h2 = pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))))

swap-h1-s : Law (₂₊ n)
swap-h1-s = pack (P.axiom (L.comm₁ S-gate (gate₁ H-gate)))

swap-h1-s2 : Law (₃₊ n)
swap-h1-s2 = pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ S-gate)))))

swap-h2-c : Law (₃₊ n)
swap-h2-c = pack (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate)))

swap-h2-h : Law (₃₊ n)
swap-h2-h = pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥)))

swap-h2-h1 : Law (₃₊ n)
swap-h2-h1 = pack (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))

swap-h2-s : Law (₃₊ n)
swap-h2-s = pack (P.axiom (L.comm₁ S-gate (gate₁ H-gate ↥)))

swap-h2-s1 : Law (₃₊ n)
swap-h2-s1 = pack (lift (P.axiom (L.comm₁ S-gate (gate₁ H-gate))))

swap-s-c1 : Law (₃₊ n)
swap-s-c1 = pack (P.sym (P.axiom (L.comm₁ S-gate (gate₂ CZ-gate))))

swap-s-h1 : Law (₂₊ n)
swap-s-h1 = pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ H-gate))))

swap-s-h2 : Law (₃₊ n)
swap-s-h2 = pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ H-gate ↥))))

swap-s-s1 : Law (₂₊ n)
swap-s-s1 = pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ S-gate))))

swap-s-s2 : Law (₃₊ n)
swap-s-s2 = pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ S-gate ↥))))

swap-s1-h : Law (₂₊ n)
swap-s1-h = pack (P.axiom (L.comm₁ H-gate (gate₁ S-gate)))

swap-s1-h2 : Law (₃₊ n)
swap-s1-h2 = pack (P.sym (lift (P.axiom (L.comm₁ S-gate (gate₁ H-gate)))))

swap-s1-s : Law (₂₊ n)
swap-s1-s = pack (P.axiom (L.comm₁ S-gate (gate₁ S-gate)))

swap-s1-s2 : Law (₃₊ n)
swap-s1-s2 = pack (P.sym (lift (P.axiom (L.comm₁ S-gate (gate₁ S-gate)))))

swap-s2-c : Law (₃₊ n)
swap-s2-c = pack (P.axiom (L.comm₂ CZ-gate (gate₁ S-gate)))

swap-s2-h : Law (₃₊ n)
swap-s2-h = pack (P.axiom (L.comm₁ H-gate (gate₁ S-gate ↥)))

swap-s2-h1 : Law (₃₊ n)
swap-s2-h1 = pack (lift (P.axiom (L.comm₁ H-gate (gate₁ S-gate))))

swap-s2-s : Law (₃₊ n)
swap-s2-s = pack (P.axiom (L.comm₁ S-gate (gate₁ S-gate ↥)))

swap-s2-s1 : Law (₃₊ n)
swap-s2-s1 = pack (lift (P.axiom (L.comm₁ S-gate (gate₁ S-gate))))
