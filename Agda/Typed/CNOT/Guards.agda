{-# OPTIONS --safe #-}
open import Data.Nat.Base using (ℕ)
module Typed.CNOT.Guards (n : ℕ) where

open import Typed.CNOT.Actions n public hiding (ℕ)
import Data.Empty
import Data.Vec.Base
open import Data.List.Base using ([] ; _∷_ ; _++_)
import Relation.Binary.PropositionalEquality as E

S = Circuit 0 0
test : G n → S
test [] = id
test (v ∷ g) = guard v ⊗ test g

Force : S → A n → Set
Force Z v = Z ⊗ add v ≈ Z ⊗ w

-- Slide the control past the zero test, or past preparation.
self : ∀ v → Force (guard v) v
self v = sym (sym interchange ◆ par refl right-unit)
     ◆ seq (sym (out v)) refl ◆ assoc ◆ seq refl (axiom sevenT)
     ◆ sym interchange ◆ par refl left-unit

force : ∀ {g v} → Span g v → Force (test g) v
force zero' = par refl (k0 (λ i → i))
force {v = v} here = par (axiom sc) refl ◆ axiom assoc₀ ◆ par refl (self v) ◆ sym (axiom assoc₀) ◆ par (axiom sc) refl
force (there s) = axiom assoc₀ ◆ par refl (force s) ◆ sym (axiom assoc₀)
force {g} (plus {a = a′} {b = b′} s t′) =
    par refl (sym (fuse a′ b′)) ◆ sym sc-l ◆ seq (force s) refl ◆ sc-before ◆ force t′

scalar-pre : ∀ {i j} {v : S} {F : Circuit i j} → F ▷ (v ⊗ id) ≈ v ⊗ F
scalar-pre = sc-after
forced : ∀ {v : A n} {Z : S} → Force Z v → Z ⊗ guard v ≈ Z
forced {v} {Z} proof =
  sym sc-l ◆ seq (sym sc-r ◆ seq refl proof ◆ sc-after) refl ◆ sc-l
  ◆ par refl ou ◆ axiom s₀

sc-assoc : ∀ {F H : S} {Y : Circuit i j} → (F ⊗ H) ⊗ Y ≈ F ⊗ H ⊗ Y
sc-assoc = axiom assoc₀
sc-swap : ∀ {F H : S} {Y : Circuit i j} → F ⊗ H ⊗ Y ≈ H ⊗ F ⊗ Y
sc-swap = sym sc-assoc ◆ par (axiom sc) refl ◆ sc-assoc
sc-merge : ∀ {Z : S} {V : Circuit i j} {U : Circuit k l} → Z ⊗ V ⊗ U ≈ (Z ⊗ V) ⊗ U
sc-merge = sym (axiom assoc₀)

-- Add a second copy of the test list, one row at a time.
absorb : ∀ {g} (h : G n) → (∀ {v} → Span h v → Span g v) → test g ⊗ test h ≈ test g
absorb [] p = axiom s₀
absorb {g} (a′ ∷ h) p = sym sc-assoc ◆ par (forced {a′} (force (p here))) refl
   ◆ absorb h (λ s → p (there s))

idemp : ∀ g → test g ⊗ test g ≈ test g
idemp g = absorb g (λ s → s)

duplication : ∀ {g} {V : Circuit i j} {U : Circuit k l} →
   (test g ⊗ V) ⊗ (test g ⊗ U) ≈ test g ⊗ (V ⊗ U)
duplication {g = J} = axiom assoc₀ ◆ par refl (axiom shift) ◆ sym sc-assoc ◆ par (idemp J) refl

holds : ∀ {g : G n} {v} → Span g v → Must g v
holds zero' xs sx = k-eval false xs
holds here xs (bx , sx) = bx
holds (there s) xs (bx , sx) = holds s xs sx
holds (plus {a = a′} {b = b′} s t′) xs sx = E.trans (sum-eval a′ b′ xs) (cong₂ _xor_ (holds s xs sx) (holds t′ xs sx))

subset : ∀ (g h : G n) (x₀ : Bits n) → Sat g x₀ → (∀ x → Sat g x → Sat h x) →
          test g ⊗ test h ≈ test g
subset g h x₀ sx p = absorb h λ { {v} s → span g v x₀ sx (λ x tx → holds s x (p x tx)) }

unsat : ∀ (g : G n) → (∀ x → Sat g x → Data.Empty.⊥) → test g ≈ z ⊗ test g
unsat g p = sym (forced {K true} (force (contradiction g p))) ◆ par refl g1 ◆ axiom sc

Rows : ℕ → Set
Rows m = Vec (A n) m

writes : Rows m → Circuit 0 m
writes [] = id
writes (v ∷ r) = emit v ⊗ writes r

values : Rows m → Bits n → Bits m
values [] xs = []
values (v ∷ r) xs = (v ! xs) ∷ values r xs

agrees : ∀ (sg : G n) (x₀ : Bits n) → Sat sg x₀ → (v r : A n) →
       (∀ x → Sat sg x → v ! x ≡ r ! x) → test sg ⊗ emit v ≈ test sg ⊗ emit r
agrees sg x₀ sx v r hyp = sym sc-after ◆ seq refl (sym (force (span sg (v ⊞ r) x₀ sx H)))
  ◆ sc-r ◆ par refl (emit-add v (v ⊞ r) ◆ E.subst (λ t′ → emit (v ⊞ (v ⊞ r)) ≈ emit t′) (undo v r) refl)
  where
    H : Must sg (v ⊞ r)
    H y sy rewrite sum-eval v r y | hyp y sy with r ! y
    ... | true = E.refl
    ... | false = E.refl

writes-agree : ∀ (sg : G n) (x₀ : Bits n) → Sat sg x₀ → (v r : Rows m) →
       (∀ x → Sat sg x → values v x ≡ values r x) → test sg ⊗ writes v ≈ test sg ⊗ writes r
writes-agree sg x₀ sx [] [] h₁ = refl
writes-agree sg x₀ sx (v ∷ l′) (r ∷ j′) h₁ = sym (duplication {g = sg})
  ◆ par (agrees sg x₀ sx v r (λ x sx → cong Data.Vec.Base.head (h₁ x sx)))
        (writes-agree sg x₀ sx l′ j′ (λ x sx → cong Data.Vec.Base.tail (h₁ x sx)))
  ◆ duplication {g = sg}
