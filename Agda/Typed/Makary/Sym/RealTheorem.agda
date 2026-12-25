{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1. Eliminate crossings into the ordered
-- Clifford calculus, and interpret the ordered derivations back in
-- the seven-rule PROP. This proof works in every ambient width.
module Typed.Makary.Sym.RealTheorem where

open import Data.Nat.Base using (ℕ ; _^_)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_ ; [_]ʷ)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
import Presentation.Properties as Q
open import Presentation.Tactic.AssociativitySolver using (module Assoc)
import Examples.Groups.Real-Clifford.Syntactics as Old
import Examples.Groups.Real-Clifford.MainTheorem as T
import Examples.Groups.Real-Clifford.Normalise as N
import Typed.Makary.Real as O
import Typed.Makary.RealTheorem as Ordered
open import Typed.Makary.Sym.Real
open import Typed.Makary.Sym.RealBinary
open import Typed.Makary.Sym.RealTernary

private variable n : ℕ

-- As in the matrix bridge for the Clifford PROP, realise a swap by
-- CNOT in alternating directions. Each CNOT is a CZ flanked by
-- Hadamards on the target. Reversal converts diagram to operator order.
SW : O.Circuit (₂₊ n)
SW = O.H • O.CZ • O.H • O.H O.↑ • O.CZ • O.H O.↑ • O.H • O.CZ • O.H

encode₀ : Gen n → O.Circuit n
encode₀ (gate₀ ⌈ g ⌉) = [ O.gate₀ g ]ʷ
encode₀ (gate₁ ⌈ g ⌉) = [ O.gate₁ g ]ʷ
encode₀ (gate₂ ⌈ g ⌉) = [ O.gate₂ g ]ʷ
encode₀ (gate₂ swap) = SW
encode₀ (gate₃ ⌈ () ⌉)
encode₀ (g ↥) = encode₀ g O.↑

encode : Circuit n → O.Circuit n
encode [ g ]ʷ = encode₀ g
encode ε = ε
encode (x • y) = encode y • encode x

⟦_⟧ : Circuit n → T.UMat (2 ^ n)
⟦ w ⟧ = T.⟦ encode w ⟧

decode₀ : O.Gen n → Gen n
decode₀ (O.gate₀ g) = gate₀ ⌈ g ⌉
decode₀ (O.gate₁ g) = gate₁ ⌈ g ⌉
decode₀ (O.gate₂ g) = gate₂ ⌈ g ⌉
decode₀ (g O.↥) = decode₀ g ↥

decode : O.Circuit n → Circuit n
decode [ g ]ʷ = [ decode₀ g ]ʷ
decode ε = ε
decode (x • y) = decode y • decode x

decode-up : (w : O.Circuit n) → decode (w O.↑) E.≡ decode w ↑
decode-up [ g ]ʷ = E.refl
decode-up ε = E.refl
decode-up (x • y) = E.cong₂ _•_ (decode-up y) (decode-up x)

private
  via : {x y : Circuit n} (e : Eqn n) →
        Assoc.to-list (n VRel,_===_) x E.≡ Assoc.to-list (n VRel,_===_) ⟪ lhs⁼ e ⟫ →
        Assoc.to-list (n VRel,_===_) ⟪ rhs⁼ e ⟫ E.≡ Assoc.to-list (n VRel,_===_) y →
        n ⊢ x ≈ y
  via {n} e l r = P.trans (Q.by-assoc (n VRel,_===_) l)
    (P.trans (prf e) (Q.by-assoc (n VRel,_===_) r))

-- A crossing decodes to itself by the derived swap expansion.
back₀ : (g : Gen n) → n ⊢ decode (encode₀ g) ≈ [ g ]ʷ
back₀ (gate₀ ⌈ g ⌉) = P.refl
back₀ (gate₁ ⌈ g ⌉) = P.refl
back₀ (gate₂ ⌈ g ⌉) = P.refl
back₀ (gate₂ swap) = via swap-expansion E.refl E.refl
back₀ (gate₃ ⌈ () ⌉)
back₀ (g ↥) = E.subst (λ x → _ ⊢ x ≈ [ g ↥ ]ʷ)
  (E.sym (decode-up (encode₀ g))) (lift (back₀ g))

back : (w : Circuit n) → n ⊢ decode (encode w) ≈ w
back [ g ]ʷ = back₀ g
back ε = P.refl
back (x • y) = P.cong (back x) (back y)

-- Each ordered rule is now a theorem, including its bottom-wire
-- instances in larger circuits.
recover : ∀ {x y} → O.R n x y → n ⊢ decode x ≈ decode y
recover (O.L.srel O.axR1) = via R1 E.refl E.refl
recover (O.L.srel O.axR2) = via R2 E.refl E.refl
recover (O.L.srel O.axR3) = via R3 E.refl E.refl
recover (O.L.srel O.axR4) = via R4 E.refl E.refl
recover (O.L.srel O.axR5) = via R5 E.refl E.refl
recover (O.L.srel O.axR10) = via R10 E.refl E.refl
recover (O.L.srel O.axR11) = via R11 E.refl E.refl
recover (O.L.srel O.axR12) = via R12 E.refl E.refl
recover (O.L.srel O.axRstar) = via Rstar E.refl E.refl
recover (O.L.srel O.axR16) = via R16 E.refl E.refl

recover (O.L.cong↑ {w = x} {y} d) = E.subst₂ (_ ⊢_≈_)
  (E.sym (decode-up x)) (E.sym (decode-up y)) (lift (recover d))
recover (O.L.comm₁ g f) = P.sym (P.axiom (comm₁ ⌈ g ⌉ (decode₀ f)))
recover (O.L.comm₂ g f) = P.sym (P.axiom (comm₂ ⌈ g ⌉ (decode₀ f)))
recover (O.L.ω↑=ω g) = P.axiom (ω↑=ω ⌈ g ⌉)

read-back : ∀ {x y} → O._⊢_≈_ n x y → n ⊢ decode x ≈ decode y
read-back P.refl = P.refl
read-back (P.sym d) = P.sym (read-back d)
read-back (P.trans d e) = P.trans (read-back d) (read-back e)
read-back (P.cong d e) = P.cong (read-back e) (read-back d)
read-back P.assoc = P.sym P.assoc
read-back P.left-unit = P.right-unit
read-back P.right-unit = P.left-unit
read-back (P.axiom r) = recover r

complete : ∀ {w v : Circuit n} → ⟦ w ⟧ T.≈ᵁ ⟦ v ⟧ → n ⊢ w ≈ v
complete {w = w} {v} e = P.trans (P.sym (back w))
  (P.trans (read-back (Ordered.complete {w = encode w} {v = encode v} e)) (back v))

-- Soundness. To commute a crossing with a word on higher wires,
-- commute the word through each gate of the three-CNOT expansion.
private
  join : ∀ {w x y : O.Circuit n} →
         Old._⊢_≈_ n (w • x) (x • w) → Old._⊢_≈_ n (w • y) (y • w) →
         Old._⊢_≈_ n (w • x • y) ((x • y) • w)
  join l r = P.trans (P.sym P.assoc) (P.trans (P.cong l P.refl)
    (P.trans P.assoc (P.trans (P.cong P.refl r) (P.sym P.assoc))))

  pass : (w : O.Circuit n) →
         Old._⊢_≈_ (₂₊ n) (w O.↑ O.↑ • SW) (SW • w O.↑ O.↑)
  pass {n} w = join low (join mid (join low (join high
    (join mid (join high (join low (join mid low)))))))
    where
    low = Old.comm-gate₁-w↑ H-gate (w O.↑)
    mid = Old.comm-gate₂-w↑↑ CZ-gate w
    high = Old.lemma-cong↑ _ _ (Old.comm-gate₁-w↑ H-gate w)

  encode-up : (w : Circuit n) → encode (w ↑) E.≡ encode w O.↑
  encode-up [ g ]ʷ = E.refl
  encode-up ε = E.refl
  encode-up (x • y) = E.cong₂ _•_ (encode-up y) (encode-up x)

-- Check the seven equations and the structural swap laws on their
-- displayed wires by certified normalisation. Widening these proofs
-- supplies every instance in a larger circuit.
valid : ∀ {x y} → n VRel, x === y → Old._⊢_≈_ n (encode x) (encode y)
valid (srel (srel axR1)) =
  (P.trans (N.normalise-ok 0 (encode (neg • neg)))
    (P.sym (N.normalise-ok 0 (encode (ε)))))
valid (srel (srel axR3)) =
  (P.trans (N.normalise-ok 1 (encode (H • H)))
    (P.sym (N.normalise-ok 1 (encode (ε)))))
valid (srel (srel axR2)) =
  (P.trans (N.normalise-ok 1 (encode (Z • Z)))
    (P.sym (N.normalise-ok 1 (encode (ε)))))
valid (srel (srel axR4)) =
  (P.trans (N.normalise-ok 1 (encode (Z • H • Z • H • Z • H • Z • H)))
    (P.sym (N.normalise-ok 1 (encode (neg)))))
valid (srel (srel axB0)) =
  (P.trans (N.normalise-ok 2 (encode (H ↑ • H • CZ • H ↑ • H • CZ • H ↑ • H)))
    (P.sym (N.normalise-ok 2 (encode (σ • CZ)))))
valid (srel (srel axBR)) =
  (P.trans (N.normalise-ok 2 (encode (H ↑ • CZ • H ↑ • CZ • H ↑ • CZ • H ↑ • CZ)))
    (P.sym (N.normalise-ok 2 (encode (Z)))))
valid (srel (srel axRstar)) =
  (P.trans (N.normalise-ok 3 (encode (CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑)))
    (P.sym (N.normalise-ok 3 (encode (CZ • H ↑ ↑ • H ↑ • H • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑)))))
valid (srel (σrel (σ-inv {n = k}))) = Ordered.widen 2 k (encode (σ • σ)) (encode (ε))
  (P.trans (N.normalise-ok 2 (encode (σ • σ)))
    (P.sym (N.normalise-ok 2 (encode (ε)))))
valid (srel (σrel (σ-nat₁ {n = k} ⌈ H-gate ⌉))) = Ordered.widen 2 k (encode (H • σ)) (encode (σ • H ↑))
  (P.trans (N.normalise-ok 2 (encode (H • σ)))
    (P.sym (N.normalise-ok 2 (encode (σ • H ↑)))))
valid (srel (σrel (σ-nat₁ {n = k} ⌈ Z-gate ⌉))) = Ordered.widen 2 k (encode (Z • σ)) (encode (σ • Z ↑))
  (P.trans (N.normalise-ok 2 (encode (Z • σ)))
    (P.sym (N.normalise-ok 2 (encode (σ • Z ↑)))))
valid (srel (σrel (σ-nat₂ {n = k} ⌈ CZ-gate ⌉))) = Ordered.widen 3 k (encode (CZ • σ ↑ • σ)) (encode (σ[ 2 ] • CZ ↑))
  (P.trans (N.normalise-ok 3 (encode (CZ • σ ↑ • σ)))
    (P.sym (N.normalise-ok 3 (encode (σ[ 2 ] • CZ ↑)))))
valid (srel (σrel (σ-nat₂ {n = k} swap))) = Ordered.widen 3 k (encode (σ • σ ↑ • σ)) (encode (σ[ 2 ] • σ ↑))
  (P.trans (N.normalise-ok 3 (encode (σ • σ ↑ • σ)))
    (P.sym (N.normalise-ok 3 (encode (σ[ 2 ] • σ ↑)))))

valid (srel (σrel (σ-nat₃ ⌈ () ⌉)))
valid (cong↑ {w = x} {y} d) = E.subst₂ (Old._⊢_≈_ _)
  (E.sym (encode-up x)) (E.sym (encode-up y)) (Old.lemma-cong↑ _ _ (valid d))
valid (comm₁ ⌈ g ⌉ f) = P.sym (Old.comm-gate₁-w↑ g (encode₀ f))
valid (comm₂ ⌈ g ⌉ f) = P.sym (Old.comm-gate₂-w↑↑ g (encode₀ f))
valid (comm₂ swap f) = P.sym (pass (encode₀ f))
valid (comm₃ ⌈ () ⌉ f)
valid (ω↑=ω ⌈ g ⌉) = P.axiom (Old.ω↑=ω g)

forward : ∀ {x y} → n ⊢ x ≈ y → Old._⊢_≈_ n (encode x) (encode y)
forward P.refl = P.refl
forward (P.sym d) = P.sym (forward d)
forward (P.trans d e) = P.trans (forward d) (forward e)
forward (P.cong d e) = P.cong (forward e) (forward d)
forward P.assoc = P.sym P.assoc
forward P.left-unit = P.right-unit
forward P.right-unit = P.left-unit
forward (P.axiom r) = valid r

sound : ∀ {w v : Circuit n} → n ⊢ w ≈ v → ⟦ w ⟧ T.≈ᵁ ⟦ v ⟧
sound d = T.sound (forward d)
