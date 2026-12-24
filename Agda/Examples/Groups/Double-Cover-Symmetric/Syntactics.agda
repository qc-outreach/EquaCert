------------------------------------------------------------------------
-- Presentations of groups
--
-- Schur's double cover of Sₙ with involutory lifts.
-- J. Wan and W. Wang, Lectures on Spin Representation Theory of
-- Symmetric Groups, §2.1, https://arxiv.org/abs/1110.0263.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Syntactics where

open import Algebra.Bundles using (Group)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Level using (0ℓ)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Presentation.GroupLike using (Grouplike ; module Group-Lemmas)
open import Word.Base using (WRel ; [_]ʷ ; ε ; _•_)

import Circuit.Base
import Examples.Groups.Symmetric.Syntactics as S
import Presentation.Base as PB
import Presentation.Properties as PP

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Gates and circuits, as in Symmetric.Syntactics

data Gate : ℕ → Set where
  z-gate : Gate 0
  t-gate : Gate 2

private module SC = Circuit.Base Gate

open SC public
  using ( Gen ; gate₀ ; gate₁ ; gate₂ ; Circuit
        ; _↥ ; _↑ ; _↓ ; _↥ᵏ_ ; _↑ᵏ_ )

pattern z-gen = gate₀ z-gate
pattern t-gen = gate₂ t-gate

z : Circuit n
z = [ z-gen ]ʷ

-- The paper's t₁ is t, t₂ is t ↑, and so on.
t : Circuit (₂₊ n)
t = [ t-gen ]ʷ

-- Lift one adjacent transposition at the same wire position.
liftᵍ : S.Gen n → Gen n
liftᵍ S.σ-gen = t-gen
liftᵍ (g S.↥) = liftᵍ g ↥

------------------------------------------------------------------------
-- Group-specific relations

infix 4 _SRel,_===_
data _SRel,_===_ : (n : ℕ) → WRel (Gen n) where
  order       : (₂₊ n) SRel, t • t === ε
  yang-baxter : (₃₊ n) SRel, t • t ↑ • t === t ↑ • t • t ↑
  z²          : n SRel, z • z === ε
  central     : (₂₊ n) SRel, z • t === t • z

------------------------------------------------------------------------
-- Structural rules. Circuit.Base.Lift-Relation would impose ordinary
-- commutation. Here comm₂ picks up z, and its other letter is a lifted
-- transposition, so that the rule never applies to a scalar.

infix 4 _VRel,_===_
data _VRel,_===_ : (n : ℕ) → WRel (Gen n) where
  srel  : ∀ {w v} → n SRel, w === v → n VRel, w === v
  cong↑ : ∀ {w v} → n VRel, w === v → (₁₊ n) VRel, w ↑ === v ↑
  comm₂ : (g : S.Gen n) → (₂₊ n) VRel,
          [ liftᵍ g ↥ ↥ ]ʷ • t === z • t • [ liftᵍ g ↥ ↥ ]ʷ
  z↑=z  : (₁₊ n) VRel, z ↑ === z

lemma-cong↑ : (w v : Circuit n) → PB._≈_ (n VRel,_===_) w v →
              PB._≈_ ((₁₊ n) VRel,_===_) (w ↑) (v ↑)
lemma-cong↑ {n} w v = PP.GenCongruence.fʷ-cong
  (n VRel,_===_) ((₁₊ n) VRel,_===_) _↥ (λ p → PB.axiom (cong↑ p))

------------------------------------------------------------------------
-- Inverses and centrality

square : (g : Gen n) → n VRel, [ g ]ʷ • [ g ]ʷ === ε
square z-gen = srel z²
square t-gen = srel order
square (g ↥) = cong↑ (square g)

grouplike : Grouplike (n VRel,_===_)
grouplike g = [ g ]ʷ , PB.axiom (square g)

comm₀ : (g : Gen n) → PB._≈_ (n VRel,_===_) (z • [ g ]ʷ) ([ g ]ʷ • z)
comm₀ z-gen = PB.refl
comm₀ t-gen = PB.axiom (srel central)
comm₀ (g ↥) = PB.trans (PB.cong (PB.sym (PB.axiom z↑=z)) PB.refl)
  (PB.trans (lemma-cong↑ _ _ (comm₀ g)) (PB.cong PB.refl (PB.axiom z↑=z)))

module Theory (n : ℕ) where
  open PB (n VRel,_===_) public
  open Group-Lemmas (n VRel,_===_) grouplike public

  z-comm : (w : Circuit n) → z • w ≈ w • z
  z-comm [ g ]ʷ  = comm₀ g
  z-comm ε       = trans right-unit (sym left-unit)
  z-comm (u • v) = trans (sym assoc)
    (trans (cleft z-comm u) (trans assoc
      (trans (cright z-comm v) (sym assoc))))

  z-cancel : (w : Circuit n) → z • z • w ≈ w
  z-cancel w = trans (sym assoc)
    (trans (cleft axiom (srel z²)) left-unit)

Cover : ℕ → Group 0ℓ 0ℓ
Cover n = Theory.•-ε-group n
