{-# OPTIONS --safe #-}
module Typed.CNOT.Zero where

open import Typed.CNOT.Copy public
import Typed.CNOT.Guards
module Z = Typed.CNOT.Guards 0

V : ∀ i → Circuit 0 i
V zero = id
V (suc i) = p ⊗ V i
T : ∀ i → Circuit i 0
T zero = id
T (suc i) = t ⊗ T i

zz : z ⊗ z ≈ z
zz = par (sym Z.g1) (sym Z.g1) ◆ Z.forced {K true} (Z.self (K true)) ◆ Z.g1

zd : ∀ {U : Circuit i j} {H : Circuit k l} → (z ⊗ U) ⊗ (z ⊗ H) ≈ z ⊗ (U ⊗ H)
zd = axiom assoc₀ ◆ par refl (axiom shift) ◆ sym (axiom assoc₀) ◆ par zz refl

project : ∀ i → z ⊗ id {i} ≈ z ⊗ (T i ▷ V i)
project zero = par refl (sym left-unit)
project (suc i) = par refl (sym tensor-id) ◆ sym zd ◆ par (axiom nine) (project i)
  ◆ zd ◆ par refl interchange

fixed : z ⊗ o ≈ z ⊗ p
fixed = sym sc-after ◆ seq refl (axiom nine) ◆ sc-r ◆
  par refl (sym assoc ◆ seq assoc refl ◆ sym (seq (axiom s₀) (axiom left)) ◆ zip)
  ◆ sym (axiom assoc₀) ◆ par zz refl

repeatV : ∀ i j → V (i + j) ≈ V i ⊗ V j
repeatV zero j = sym (axiom left)
repeatV (suc i) j = par refl (repeatV i j) ◆ sym (axiom assoc₁)

V₁ : V 1 ≈ p
V₁ = axiom bare
V₂ : V 2 ≈ p ⊗ p
V₂ = par refl V₁

live : (U : C.Circuit i j) → z ⊗ V i ▷ F U ≈ z ⊗ V j
live C.id = right-unit
live (C.box prep) = sc-before ◆ par refl (sym V₁)
live (C.box assertion) = sc-l ◆ par refl (seq V₁ refl ◆ axiom six)
live (C.box cx) = sc-l ◆ par refl (seq V₂ refl ◆ seq (sym zag) refl ◆ assoc ◆ seq refl (axiom fourP)
      ◆ sym interchange ◆ par left-unit refl)
    ◆ sym zd ◆ par refl fixed ◆ zd ◆ par refl (sym V₂)
live (C.box swap) = sc-l ◆ par refl (seq V₂ (sym (axiom swap1)) ◆ axiom natural ◆ seq (axiom swap0) refl ◆ left-unit ◆ sym V₂)
live (U C.▷ H) = push (live U) ◆ live H
live (C._⊗_ {m = i} {n = j} {p = k} {q = l} U H) =
    seq (par refl (repeatV i k) ◆ sym zd) refl ◆ sym interchange ◆ par (live U) (live H) ◆ zd ◆ par refl (sym (repeatV j l))

dead : (U : C.Circuit i j) → z ⊗ F U ≈ T i ▷ z ⊗ V j
dead {i} U = sym sc-before ◆ seq (project i ◆ sym sc-r) refl ◆ assoc ◆ seq refl (live U)
