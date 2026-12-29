{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Placement (κ₀ : ℕ) (aff : Bool) where

open import Word.Base using (WRel ; [_]ʷ ; ε ; _•_ ; wmap)
import Presentation.Base as P
import Presentation.Properties as PP
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Semantics κ₀ using (Op ; _≐_)
import Circuit.DyadicCNOT.Interpretation κ₀ aff as I
import Circuit.DyadicCNOT.Soundness κ₀ aff as S
import Circuit.Nary.Arity Gate as A
private variable n : ℕ

-- Every gate in this signature has arity at most two. The two
-- representations of a placed letter are therefore isomorphic.
letter : A.Placed n → Gen n
letter (A.start (ω-gate a) r) = ω-gen a
letter (A.start (X-gate a) r) = X-gen a
letter (A.start T-gate r) = T-gen
letter (A.start CNOT-gate r) = CNOT-gen
letter (A.start SWAP-gate r) = SWAP-gen
letter (A.shift p) = letter p ↥

decode : A.Circuit n → Circuit n
decode = wmap letter

private
  left : (g : Gen n) → letter (A.includeGate g) ≡ g
  left (ω-gen a) = E.refl
  left (X-gen a) = E.refl
  left T-gen = E.refl
  left CNOT-gen = E.refl
  left SWAP-gen = E.refl
  left (g ↥) = E.cong _↥ (left g)

  right : (p : A.Placed n) → A.includeGate (letter p) ≡ p
  right (A.start (ω-gate a) r) = E.refl
  right (A.start (X-gate a) r) = E.refl
  right (A.start T-gate r) = E.refl
  right (A.start CNOT-gate r) = E.refl
  right (A.start SWAP-gate r) = E.refl
  right (A.shift p) = E.cong A.shift (right p)

  left-word : (u : Circuit n) → decode (A.includeWord u) ≡ u
  left-word [ g ]ʷ = E.cong [_]ʷ (left g)
  left-word ε = E.refl
  left-word (a • b) = E.cong₂ _•_ (left-word a) (left-word b)

  right-word : (u : A.Circuit n) → A.includeWord (decode u) ≡ u
  right-word [ g ]ʷ = E.cong [_]ʷ (right g)
  right-word ε = E.refl
  right-word (a • b) = E.cong₂ _•_ (right-word a) (right-word b)

  inc-up : (u : Circuit n) → A.includeWord (u ↑) ≡ wmap A.shift (A.includeWord u)
  inc-up [ g ]ʷ = E.refl
  inc-up ε = E.refl
  inc-up (a • b) = E.cong₂ _•_ (inc-up a) (inc-up b)

  dec-up : (u : A.Circuit n) → decode (wmap A.shift u) ≡ decode u ↑
  dec-up [ g ]ʷ = E.refl
  dec-up ε = E.refl
  dec-up (a • b) = E.cong₂ _•_ (dec-up a) (dec-up b)

-- Only the equations of the presentation and symmetry are specified
-- here. Circuit.Nary.Arity supplies shift, interchange and scalar placement.
data Original : ∀ n → WRel (A.Placed n) where
  include : ∀ {u v} → n Prop, u === v → Original n (A.includeWord u) (A.includeWord v)

module Rules = A.Theory Original
open Rules using (Law ; rule ; under ; disjoint ; _≈_)

private
  send : ∀ {u v} → n VRel, u === v → Law n (A.includeWord u) (A.includeWord v)
  send (srel p) = rule (include p)
  send (cong↑ {w = w} {v} p) rewrite inc-up w | inc-up v = under (send p)
  send (comm₁ g h) = disjoint g (A.includeGate h)
  send (comm₂ g h) = disjoint g (A.includeGate h)
  send (ω↑=ω g) = Rules.scalar g

  receive : ∀ {u v} → Law n u v → n VRel, decode u === decode v
  receive (rule (include {u = u} {v} p)) rewrite left-word u | left-word v = srel p
  receive (under {u = u} {v} p) rewrite dec-up u | dec-up v = cong↑ (receive p)
  receive (disjoint (X-gate a) p) = comm₁ (X-gate a) (letter p)
  receive (disjoint T-gate p) = comm₁ T-gate (letter p)
  receive (disjoint CNOT-gate p) = comm₂ CNOT-gate (letter p)
  receive (disjoint SWAP-gate p) = comm₂ SWAP-gate (letter p)
  receive (Rules.scalar (ω-gate a)) = ω↑=ω (ω-gate a)

encode-proof : ∀ {u v} → n ⊢ u ≈ v → A.includeWord u ≈ A.includeWord v
encode-proof {n} = PP.GenCongruence.fʷ-cong (n VRel,_===_) (Law n) A.includeGate (λ p → P.axiom (send p))

decode-proof : ∀ {u v : A.Circuit n} → u ≈ v → n ⊢ decode u ≈ decode v
decode-proof {n} = PP.GenCongruence.fʷ-cong (Law n) (n VRel,_===_) letter (λ p → P.axiom (receive p))

eval : A.Circuit n → Op n
eval u = I.⟦ decode u ⟧

sound : ∀ {u v : A.Circuit n} → u ≈ v → eval u ≐ eval v
sound p = S.sound (decode-proof p)

recover : ∀ {u v : A.Circuit n} → n ⊢ decode u ≈ decode v → u ≈ v
recover {u = u} {v} p = E.subst₂ _≈_ (right-word u) (right-word v) (encode-proof p)
