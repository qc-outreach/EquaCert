{-# OPTIONS --safe #-}
module Typed.CNOT.Copy where

open import Typed.CNOT.Rules public
open import Typed.CNOT.Source public using (module C ; prep ; assertion ; cx ; swap)
import Typed.CNOT.Source as Src
open W 0 public
F : C.Circuit i j → Circuit i j
F = Src.lift 0

symmetry : d ▷ s ≈ d
symmetry = seq refl (sym (axiom one)) ◆ assoc ◆ seq refl (del (axiom two))
   ◆ seq refl (assoc ◆ seq refl assoc) ◆ push step ◆ push (axiom sevenP) ◆ push (axiom send)
   where
     step : w ⊗ o ▷ s ≈ o ⊗ w
     step = seq (sym (axiom send)) refl ◆ assoc ◆ seq refl (axiom shuffle) ◆ right-unit

special : d ▷ e ≈ w
special = assoc ◆ seq refl (del (axiom two)) ◆ sym interchange ◆ par left-unit ou ◆ axiom right

cancel-Δ : ∀ i → Δ i ▷ ∇ i ≈ id
cancel-Δ zero = left-unit
cancel-Δ (suc i) = assoc ◆ seq refl (del (axiom shuffle)) ◆ sym interchange ◆ par special (cancel-Δ i) ◆ tensor-id

dup-cong : ∀ {A B} → A ≈ B → ∀ i → dup A i ≈ dup B i
dup-cong p′ zero = refl
dup-cong p′ (suc i) = seq (par p′ (dup-cong p′ i)) refl

symmetric : ∀ i → Δ i ▷ β i i ≈ Δ i
symmetric i = axiom (dup-swap d i) ◆ dup-cong symmetry i

copy-start : p ▷ d ≈ p ⊗ p
copy-start = push (seq (sym (axiom bare)) refl ◆ zip)
   ◆ seq (sym zag) refl ◆ assoc ◆ seq refl (axiom fourP) ◆ sym interchange
   ◆ par left-unit (assoc ◆ seq refl xx ◆ right-unit)

copy-end : d ▷ (t ⊗ t) ≈ t
copy-end = assoc ◆ seq refl (seq refl (sym zip) ◆ push (axiom fourT)
   ◆ sym interchange ◆ par right-unit refl)
   ◆ sym interchange ◆ par left-unit ou ◆ axiom bareT

-- With two extra wires prepared in zero, copying commutes with CX.
right₄ : f ▷ g ▷ a ▷ b ≈ b ▷ f ▷ g ▷ q ▷ a
right₄ = f ≪ g ≪ commute c c
  ◆ f ≪ slide (sym (axiom b-g))
  ◆ slide step ◆ seq refl assoc
  ◆ b ≪ slide (sym (axiom f-q))
  ◆ b ≪ f ≪ slide (axiom q-g)
  where
    step : f ▷ b ≈ b ▷ q ▷ f
    step = seq refl (sym right-unit ◆ seq refl (sym f-f))
      ◆ seq refl (sym assoc) ◆ sym assoc ◆ seq (axiom b-f) refl ◆ assoc

left₄ : a ▷ f ▷ g ≈ f ▷ g ▷ q ▷ a
left₄ = slide (axiom a-f) ◆ seq refl step
  where
    step : a ▷ g ≈ g ▷ q ▷ a
    step = seq refl (sym right-unit ◆ seq refl (sym (sym interchange ◆ par (axiom two) left-unit ◆ tensor-id)))
      ◆ seq refl (sym assoc) ◆ sym assoc ◆ seq (axiom a-g) refl ◆ assoc

w₂ : Circuit 2 2
w₂ = id
P : Circuit 2 4
P = w₂ ⊗ (o ⊗ o)

quiet : P ▷ b ≈ P
quiet = sym interchange ◆ par left-unit
   (seq (sym zag) refl ◆ assoc ◆ seq refl (axiom sevenP) ◆ zag)

front : c ▷ P ≈ P ▷ a
front = seq (sym (axiom right₂)) refl ◆ zip ◆ sym zag

copy-CX : c ▷ Δ 2 ≈ Δ 2 ▷ c ⊗ c
copy-CX = seq refl form ◆ slide front ◆ seq refl left₄ ◆ seq (sym quiet) refl
   ◆ assoc ◆ seq refl (sym right₄) ◆ seq refl (seq refl (seq refl zip)) ◆ seq refl (sym assoc) ◆ sym assoc ◆ seq (sym form) refl
   where
     form : Δ 2 ≈ P ▷ f ▷ g
     form = axiom (du2 d) ◆ axiom arrange

copy : (U : C.Circuit i j) → F U ▷ Δ j ≈ Δ i ▷ F U ⊗ F U
copy C.id = left-unit ◆ sym right-unit ◆ seq refl (sym tensor-id)
copy (C.box prep) = seq refl (axiom (du1 d)) ◆ copy-start ◆ sym left-unit
copy (C.box assertion) = right-unit ◆ sym copy-end ◆ seq (sym (axiom (du1 d))) refl
copy (C.box cx) = copy-CX
copy (C.box swap) = axiom (dup-cong-s d)
copy (U C.▷ V) = assoc ◆ seq refl (copy V) ◆ slide (copy U) ◆ seq refl (sym interchange)
copy (C._⊗_ {m = i} {n = j} {p = k} {q = l} U V) =
  seq refl (axiom (duplicate d j l)) ◆ sym assoc
  ◆ seq (sym interchange ◆ par (copy U) (copy V) ◆ interchange) refl ◆ assoc
  ◆ seq refl (axiom (route-around (F U) (F U) (F V) (F V)))
  ◆ push (sym (axiom (duplicate d i k)))
