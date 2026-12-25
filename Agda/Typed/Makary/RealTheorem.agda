{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 3.2. The two presentations have exactly the
-- same generators. Derive the old relations in the smaller theory and
-- send each retained equation back through a checked normal form.
module Typed.Makary.RealTheorem where

open import Data.Nat.Base using (ℕ ; _+_)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_ ; [_]ʷ)
import Presentation.Base as P
import Presentation.Properties as Q
import Examples.Groups.Real-Clifford.Syntactics as Old
import Examples.Groups.Real-Clifford.MainTheorem as T
import Examples.Groups.Real-Clifford.Normalise as N
open import Typed.Makary.Replay using (module Map)
open import Typed.Makary.Real
open import Typed.Makary.RealDeductions

private variable n : ℕ

-- Account for the different order of disjoint gates in a column.
back : ∀ {x y} → Old._VRel,_===_ n x y → n ⊢ x ≈ y
back (Old.srel Old.R₁) = Q.by-assoc-and (R _)
  (prove (neg • neg)
         (ε)
    (at 0 R1 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₂) = Q.by-assoc-and (R _)
  (prove (Z • Z)
         (ε)
    (at 0 R2 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₃) = Q.by-assoc-and (R _)
  (prove (H • H)
         (ε)
    (at 0 R3 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₄) = Q.by-assoc-and (R _)
  (prove (H • Z • H • Z • H • Z • H • Z)
         (neg)
    (at 0 R4 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₅) = Q.by-assoc-and (R _)
  (prove (CZ • CZ)
         (ε)
    (at 0 R5 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₆) = Q.by-assoc-and (R _)
  (prove (CZ • Z ↑)
         (Z ↑ • CZ)
    (at 0 R6 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₇) = Q.by-assoc-and (R _)
  (prove (CZ • Z)
         (Z • CZ)
    (at 0 R7 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₈) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ • Z ↑ • H ↑)
         (H ↑ • Z • Z ↑ • H ↑ • CZ)
    (at 0 R8 ∷
     at 1 (pack (P.axiom (L.comm₁ Z-gate (gate₁ Z-gate)))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₉) = Q.by-assoc-and (R _)
  (prove (CZ • H • Z • H)
         (H • Z • Z ↑ • H • CZ)
    (at 0 R9 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₀) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ • CZ • H ↑)
         (Z • H ↑ • CZ • H ↑ • CZ)
    (at 0 R10 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₁) = Q.by-assoc-and (R _)
  (prove (CZ • H • CZ • H)
         (H • Z ↑ • CZ • H • CZ)
    (at 0 R11 ∷
     at 0 (pack (P.axiom (L.comm₁ H-gate (gate₁ Z-gate)))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₂) = Q.by-assoc-and (R _)
  (prove (CZ • H • H ↑ • CZ • H • H ↑ • CZ • H)
         (H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ)
    (at 0 R12 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₃) = Q.by-assoc-and (R _)
  (prove (CZ • CZ ↑)
         (CZ ↑ • CZ)
    (at 0 R13 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₄) = Q.by-assoc-and (R _)
  (prove (H • CZ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H)
         (H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
    (at 0 R14 ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₅) = Q.by-assoc-and (R _)
  (prove (CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
         (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ)
    (at 0 R15 ∷
     at 5 (pack (P.sym (P.axiom (L.comm₂ CZ-gate (gate₁ H-gate))))) ∷ []) E.refl) E.refl E.refl
back (Old.srel Old.R₁₆) = Q.by-assoc-and (R _)
  (prove (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ)
         (CZ • H • H ↑ • CZ • H • H ↑ • CZ ↑)
    (at 0 R16 ∷
     at 4 (pack (P.axiom (L.comm₁ H-gate (gate₁ H-gate)))) ∷ []) E.refl) E.refl E.refl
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
pad k (Old.srel Old.R₁) = P.axiom (Old.srel Old.R₁)
pad k (Old.srel Old.R₂) = P.axiom (Old.srel Old.R₂)
pad k (Old.srel Old.R₃) = P.axiom (Old.srel Old.R₃)
pad k (Old.srel Old.R₄) = P.axiom (Old.srel Old.R₄)
pad k (Old.srel Old.R₅) = P.axiom (Old.srel Old.R₅)
pad k (Old.srel Old.R₆) = P.axiom (Old.srel Old.R₆)
pad k (Old.srel Old.R₇) = P.axiom (Old.srel Old.R₇)
pad k (Old.srel Old.R₈) = P.axiom (Old.srel Old.R₈)
pad k (Old.srel Old.R₉) = P.axiom (Old.srel Old.R₉)
pad k (Old.srel Old.R₁₀) = P.axiom (Old.srel Old.R₁₀)
pad k (Old.srel Old.R₁₁) = P.axiom (Old.srel Old.R₁₁)
pad k (Old.srel Old.R₁₂) = P.axiom (Old.srel Old.R₁₂)
pad k (Old.srel Old.R₁₃) = P.axiom (Old.srel Old.R₁₃)
pad k (Old.srel Old.R₁₄) = P.axiom (Old.srel Old.R₁₄)
pad k (Old.srel Old.R₁₅) = P.axiom (Old.srel Old.R₁₅)
pad k (Old.srel Old.R₁₆) = P.axiom (Old.srel Old.R₁₆)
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
forward (L.srel (axR1 {n})) = widen 0 n
  (neg • neg) (ε)
  (P.trans (N.normalise-ok 0 (neg • neg))
    (P.sym (N.normalise-ok 0 (ε))))
forward (L.srel (axR2 {n})) = widen 1 n
  (Z • Z) (ε)
  (P.trans (N.normalise-ok 1 (Z • Z))
    (P.sym (N.normalise-ok 1 (ε))))
forward (L.srel (axR3 {n})) = widen 1 n
  (H • H) (ε)
  (P.trans (N.normalise-ok 1 (H • H))
    (P.sym (N.normalise-ok 1 (ε))))
forward (L.srel (axR4 {n})) = widen 1 n
  (H • Z • H • Z • H • Z • H • Z) (neg)
  (P.trans (N.normalise-ok 1 (H • Z • H • Z • H • Z • H • Z))
    (P.sym (N.normalise-ok 1 (neg))))
forward (L.srel (axR5 {n})) = widen 2 n
  (CZ • CZ) (ε)
  (P.trans (N.normalise-ok 2 (CZ • CZ))
    (P.sym (N.normalise-ok 2 (ε))))
forward (L.srel (axR10 {n})) = widen 2 n
  (CZ • H ↑ • CZ • H ↑) (Z • H ↑ • CZ • H ↑ • CZ)
  (P.trans (N.normalise-ok 2 (CZ • H ↑ • CZ • H ↑))
    (P.sym (N.normalise-ok 2 (Z • H ↑ • CZ • H ↑ • CZ))))
forward (L.srel (axR11 {n})) = widen 2 n
  (CZ • H • CZ • H) (Z ↑ • H • CZ • H • CZ)
  (P.trans (N.normalise-ok 2 (CZ • H • CZ • H))
    (P.sym (N.normalise-ok 2 (Z ↑ • H • CZ • H • CZ))))
forward (L.srel (axR12 {n})) = widen 2 n
  (CZ • H • H ↑ • CZ • H • H ↑ • CZ • H) (H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ)
  (P.trans (N.normalise-ok 2 (CZ • H • H ↑ • CZ • H • H ↑ • CZ • H))
    (P.sym (N.normalise-ok 2 (H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ))))
forward (L.srel (axRstar {n})) = widen 3 n
  (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑) (H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ)
  (P.trans (N.normalise-ok 3 (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑))
    (P.sym (N.normalise-ok 3 (H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ))))
forward (L.srel (axR16 {n})) = widen 3 n
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ) (CZ • H • H ↑ • CZ • H ↑ • H • CZ ↑)
  (P.trans (N.normalise-ok 3 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ))
    (P.sym (N.normalise-ok 3 (CZ • H • H ↑ • CZ • H ↑ • H • CZ ↑))))
forward (L.cong↑ p) = Old.lemma-cong↑ _ _ (forward p)
forward (L.comm₁ h g) = P.axiom (Old.comm₁ h g)
forward (L.comm₂ h g) = P.axiom (Old.comm₂ h g)
forward (L.ω↑=ω h) = P.axiom (Old.ω↑=ω h)

sound : ∀ {w v : Circuit n} → n ⊢ w ≈ v → T.⟦ w ⟧ T.≈ᵁ T.⟦ v ⟧
sound {n} p = T.sound (Map.map {A = R n} {B = Old._VRel,_===_ n} forward p)
