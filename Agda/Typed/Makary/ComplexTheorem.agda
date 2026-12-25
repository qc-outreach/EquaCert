{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 3.2. The two presentations have exactly the
-- same generators. Derive the old relations in the smaller theory and
-- send each retained equation back through a checked normal form.
module Typed.Makary.ComplexTheorem where

open import Data.Nat.Base using (ℕ ; _+_)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_ ; [_]ʷ)
import Presentation.Base as P
import Presentation.Properties as Q
import Examples.Groups.Qubit-Clifford.Syntactics as Old
import Examples.Groups.Qubit-Clifford.MainTheorem as T
import Examples.Groups.Qubit-Clifford.Normalise as N
open import Typed.Makary.Replay using (module Map)
open import Typed.Makary.Complex
open import Typed.Makary.ComplexDeductions

private variable n : ℕ

-- Account for the different order of disjoint gates in a column.
back : ∀ {x y} → Old._VRel,_===_ n x y → n ⊢ x ≈ y
back (Old.srel Old.C₁) = Q.by-assoc-and (R _)
  (prove (ω • ω • ω • ω • ω • ω • ω • ω)
         (ε)
    (at 0 C1 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₂) = Q.by-assoc-and (R _)
  (prove (H • H)
         (ε)
    (at 0 C2 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₃) = Q.by-assoc-and (R _)
  (prove (S • S • S • S)
         (ε)
    (at 0 C3 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₄) = Q.by-assoc-and (R _)
  (prove (S • H • S • H • S • H)
         (ω)
    (at 0 (rev C2) ∷
     at 1 C4 ∷
     at 0 (central 1 H) ∷
     at 1 C2 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₅) = Q.by-assoc-and (R _)
  (prove (CZ • CZ)
         (ε)
    (at 0 C5 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₆) = Q.by-assoc-and (R _)
  (prove (CZ • S ↑)
         (S ↑ • CZ)
    (at 0 C6 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₇) = Q.by-assoc-and (R _)
  (prove (CZ • S)
         (S • CZ)
    (at 0 C7 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₈) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ • S ↑ • S ↑ • H ↑)
         (H ↑ • S ↑ • S ↑ • H ↑ • S • S • CZ)
    (at 0 C8 ∷
     at 2 (pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ S-gate))))) ∷
     at 4 (pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ H-gate))))) ∷
     at 3 (pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ H-gate))))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₉) = Q.by-assoc-and (R _)
  (prove (CZ • H • S • S • H)
         (H • S • S • H • S ↑ • S ↑ • CZ)
    (at 0 C9 ∷
     at 4 (pack (P.axiom (L.comm₁ H-gate (gate₁ S-gate)))) ∷
     at 3 (pack (P.axiom (L.comm₁ H-gate (gate₁ S-gate)))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₀) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ • CZ)
         (ω • ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • S • CZ • H ↑ • S ↑)
    (at 0 C10 ∷
     at 9 (pack (P.sym (P.axiom (L.comm₁ S-gate (gate₁ S-gate))))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₁) = Q.by-assoc-and (R _)
  (prove (CZ • H • CZ)
         (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • CZ • H • S)
    (at 0 C11 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₂) = Q.by-assoc-and (R _)
  (prove (CZ • CZ ↑)
         (CZ ↑ • CZ)
    (at 0 (rev C12) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₃) = Q.by-assoc-and (R _)
  (prove (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
         (CZ • H ↑ • H • CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H ↑ • H • CZ)
    (at 7 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))) ∷
     at 8 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₂ CZ-gate))))) ∷
     at 9 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))) ∷
     at 10 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥))))) ∷
     at 0 C13 ∷
     at 1 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))) ∷
     at 4 (pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))))) ∷
     at 11 (pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate))))) ∷
     at 10 (pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))))) ∷
     at 9 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate ↥))))) ∷
     at 8 (pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate))))) ∷
     at 7 (pack (P.sym (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))))) ∷
     at 10 (pack (P.sym (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₄) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
         (ε)
    (at 1 (pack (lift (P.axiom (L.comm₁ H-gate (gate₁ H-gate))))) ∷
     at 0 C14 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.C₁₅) = Q.by-assoc-and (R _)
  (prove (CZ ↑ • H • H ↑ • CZ • H ↑ • H • CZ • CZ ↑ • H ↑ • H • CZ • H ↑ • H • CZ • CZ ↑ • H ↑ • H • CZ • H ↑ • H • CZ)
         (ε)
    (at 4 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷
     at 8 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷
     at 11 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷
     at 15 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷
     at 18 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷
     at 0 C15 ∷ []) E.refl) E.refl E.refl
back (Old.cong↑ p) = lift (back p)
back (Old.comm₁ h g) = P.axiom (L.comm₁ h g)
back (Old.comm₂ h g) = P.axiom (L.comm₂ h g)
back (Old.ω↑=ω h) = P.axiom (L.ω↑=ω h)

complete : ∀ {w v : Circuit n} → T.⟦ w ⟧ T.≈ᵁ T.⟦ v ⟧ → n ⊢ w ≈ v
complete {n} e = Map.map {A = Old._VRel,_===_ n} {B = R n} back (T.complete e)

-- Padding above the displayed wires commutes with shifting below.
align : (w : Circuit n) (k : ℕ) → (w ↑) ↓ᵏ k E.≡ (w ↓ᵏ k) ↑
align ε k = E.refl
align [ g ]ʷ k = E.refl
align (x • y) k = E.cong₂ _•_ (align x k) (align y k)

pad : (k : ℕ) → ∀ {x y : Circuit n} → Old._VRel,_===_ n x y →
      Old._⊢_≈_ (n + k) (x ↓ᵏ k) (y ↓ᵏ k)
pad k (Old.srel Old.C₁) = P.axiom (Old.srel Old.C₁)
pad k (Old.srel Old.C₂) = P.axiom (Old.srel Old.C₂)
pad k (Old.srel Old.C₃) = P.axiom (Old.srel Old.C₃)
pad k (Old.srel Old.C₄) = P.axiom (Old.srel Old.C₄)
pad k (Old.srel Old.C₅) = P.axiom (Old.srel Old.C₅)
pad k (Old.srel Old.C₆) = P.axiom (Old.srel Old.C₆)
pad k (Old.srel Old.C₇) = P.axiom (Old.srel Old.C₇)
pad k (Old.srel Old.C₈) = P.axiom (Old.srel Old.C₈)
pad k (Old.srel Old.C₉) = P.axiom (Old.srel Old.C₉)
pad k (Old.srel Old.C₁₀) = P.axiom (Old.srel Old.C₁₀)
pad k (Old.srel Old.C₁₁) = P.axiom (Old.srel Old.C₁₁)
pad k (Old.srel Old.C₁₂) = P.axiom (Old.srel Old.C₁₂)
pad k (Old.srel Old.C₁₃) = P.axiom (Old.srel Old.C₁₃)
pad k (Old.srel Old.C₁₄) = P.axiom (Old.srel Old.C₁₄)
pad k (Old.srel Old.C₁₅) = P.axiom (Old.srel Old.C₁₅)
pad k (Old.cong↑ {w = x} {v = y} p) = P.trans (P.refl' (Old._VRel,_===_ _) (align x k))
  (P.trans (Old.lemma-cong↑ _ _ (pad k p)) (P.sym (P.refl' (Old._VRel,_===_ _) (align y k))))
pad k (Old.comm₁ h g) = P.axiom (Old.comm₁ h (g ↧ᵏ k))
pad k (Old.comm₂ h g) = P.axiom (Old.comm₂ h (g ↧ᵏ k))
pad k (Old.ω↑=ω h) = P.axiom (Old.ω↑=ω h)

widen : (d k : ℕ) (x y : Circuit d) → Old._⊢_≈_ d x y →
        Old._⊢_≈_ (d + k) (x ↓ᵏ k) (y ↓ᵏ k)
widen d k x y = Q.GenCongruence.fʷ-cong (Old._VRel,_===_ d)
  (Old._VRel,_===_ (d + k)) (_↧ᵏ k) (pad k)

-- Normalise on just the displayed wires, then extend the derivation.
forward : ∀ {x y} → R n x y → Old._⊢_≈_ n x y
forward (L.srel (axC1 {n})) = widen 0 n
  (ω • ω • ω • ω • ω • ω • ω • ω) (ε)
  (P.trans (N.normalise-ok 0 (ω • ω • ω • ω • ω • ω • ω • ω))
    (P.sym (N.normalise-ok 0 (ε))))
forward (L.srel (axC2 {n})) = widen 1 n
  (H • H) (ε)
  (P.trans (N.normalise-ok 1 (H • H))
    (P.sym (N.normalise-ok 1 (ε))))
forward (L.srel (axC3 {n})) = widen 1 n
  (S • S • S • S) (ε)
  (P.trans (N.normalise-ok 1 (S • S • S • S))
    (P.sym (N.normalise-ok 1 (ε))))
forward (L.srel (axC4 {n})) = widen 1 n
  (H • S • H • S • H • S) (ω)
  (P.trans (N.normalise-ok 1 (H • S • H • S • H • S))
    (P.sym (N.normalise-ok 1 (ω))))
forward (L.srel (axC5 {n})) = widen 2 n
  (CZ • CZ) (ε)
  (P.trans (N.normalise-ok 2 (CZ • CZ))
    (P.sym (N.normalise-ok 2 (ε))))
forward (L.srel (axC10 {n})) = widen 2 n
  (CZ • H ↑ • CZ) (ω • ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑)
  (P.trans (N.normalise-ok 2 (CZ • H ↑ • CZ))
    (P.sym (N.normalise-ok 2 (ω • ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑))))
forward (L.srel (axC11 {n})) = widen 2 n
  (CZ • H • CZ) (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • CZ • H • S)
  (P.trans (N.normalise-ok 2 (CZ • H • CZ))
    (P.sym (N.normalise-ok 2 (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • CZ • H • S))))
forward (L.srel (axC14 {n})) = widen 3 n
  (CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑) (ε)
  (P.trans (N.normalise-ok 3 (CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑))
    (P.sym (N.normalise-ok 3 (ε))))
forward (L.cong↑ p) = Old.lemma-cong↑ _ _ (forward p)
forward (L.comm₁ h g) = P.axiom (Old.comm₁ h g)
forward (L.comm₂ h g) = P.axiom (Old.comm₂ h g)
forward (L.ω↑=ω h) = P.axiom (Old.ω↑=ω h)

sound : ∀ {w v : Circuit n} → n ⊢ w ≈ v → T.⟦ w ⟧ T.≈ᵁ T.⟦ v ⟧
sound {n} p = T.sound (Map.map {A = R n} {B = Old._VRel,_===_ n} forward p)
