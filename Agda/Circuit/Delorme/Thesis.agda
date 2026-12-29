{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Thesis (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Nat.Base using (ℕ ; suc)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; compile ; cx ; guardZ ; short)
import Circuit.Delorme.Coefficients A neg half π S as Coeff

-- Delorme §3.1, Fig. 2 and Definition 3.9. We use explicit circuits
-- for structural wire permutations in the forward-CX alphabet.
import Circuit.Delorme.Target A neg half π S as Target
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Reference A neg half π S as Reference
import Circuit.Delorme.Auxiliary as Result
import Circuit.Delorme.RoutingMatrix as Matrices
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-comm ; +-assoc ; +-identityʳ)
import Relation.Binary.PropositionalEquality as Eq
open Code using (End)
open C using (box ; id ; _▷_ ; _⊗_)
module Layout = Place.Layout Place.front Place.back
open Layout public using () renaming (ordered to λⁿ)

H = box Q.H
CX = box Q.CX
τ = π +θ π
π/2 = half π
π/4 = half π/2

-- The two directions of CX are encoded on the same pair of wires.
σ : End 2
σ = CX ▷ Place.reverse-CX 0 ▷ CX

-- Move the rightmost wire to the left of m wires.
cross : ∀ m → End (suc m)
cross 0 = id
cross (suc m) = id {1} ⊗ cross m ▷ σ ⊗ id {m}

-- Circuit.Typed.Diagram supplies interchange, sequential associativity and units.
-- Spell out the structural wire equations separately from the ten axioms.
data Structural : C.Rule where
  left : ∀ {m} (f : End m) → Structural (id {0} ⊗ f) f
  right : ∀ {m} (f : End m) →
    Structural (Eq.subst End (+-identityʳ m) (f ⊗ id {0})) f
  regroup : ∀ {i j k} (f : End i) (g : End j) (h : End k) →
    Structural (Eq.subst End (+-assoc i j k) ((f ⊗ g) ⊗ h)) (f ⊗ g ⊗ h)
  involution : Structural (σ ▷ σ) id
  natural : ∀ {m} (f : End m) →
    Structural (Eq.subst End (+-comm m 1) (f ⊗ id {1}) ▷ cross m)
               (cross m ▷ id {1} ⊗ f)

module Theory (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  -- In (zₙ), n counts the extra controls beyond the first two.
  data Aᵤ : C.Rule where
    p : Aᵤ (box (Q.scalar τ)) id
    p+ : ∀ a b → Aᵤ (box (Q.scalar a) ▷ box (Q.scalar b)) (box (Q.scalar (a +θ b)))
    z-period : Aᵤ (box (Q.P τ)) id
    hh : Aᵤ (H ▷ H) id
    h : Aᵤ H (short (zxz (neg π/4) π/2 π/2 π/2))
    e : ∀ a b c {s i j k} → Euler a b c Eq.≡ (s , i , j , k) →
        Aᵤ (short (X a • Z b • X c)) (short (zxz s i j k))
    bg : Aᵤ (CX ▷ Place.reverse-CX 0) (σ ▷ CX)
    cx-phase : ∀ a → Aᵤ (CX ▷ box (Q.P a) ⊗ id {1} ▷ CX) (box (Q.P a) ⊗ id {1})
    cz : Aᵤ (id {1} ⊗ H ▷ CX ▷ id {1} ⊗ H)
            (box (Q.P π/2) ⊗ box (Q.P π/2) ▷ CX ▷ id {1} ⊗ box (Q.P (neg π/2)) ▷ CX)
    zₙ : ∀ n → Aᵤ (λⁿ (suc (suc n)) (Z τ)) id

  data QC : C.Rule where
    wire : ∀ {m n} {f g : C.Circuit m n} → Structural f g → QC f g
    ax : ∀ {m n} {f g : C.Circuit m n} → Aᵤ f g → QC f g

  module T = C.Theory QC
  module Routing = Layout.In QC
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom)
  module Prior = Reference.Presentation.In Euler QC

  -- Cancel the two explicit routes by adjacent swap involutivity.
  swap² : ∀ n → (σ ⊗ id {suc n}) ▷ (σ ⊗ id {suc n}) ≈ id
  swap² n = trans (sym T.interchange)
    (trans (par (axiom (wire involution)) T.left-unit) T.tensor-id)

  lift² : ∀ {i} {f g : End i} → f ▷ g ≈ id → id {1} ⊗ f ▷ id {1} ⊗ g ≈ id
  lift² eq = trans (sym T.interchange) (trans (par T.left-unit eq) T.tensor-id)

  nested : ∀ {i} {a b c d : End i} → a ▷ d ≈ id → b ▷ c ≈ id →
           (a ▷ b) ▷ (c ▷ d) ≈ id
  nested outer inner = trans T.assoc (trans (seq refl (trans (sym T.assoc)
    (trans (seq inner refl) T.left-unit))) outer)

  fb : ∀ n → Place.front n ▷ Place.back n ≈ id
  fb 0 = T.left-unit
  fb (suc n) = nested (lift² (fb n)) (swap² n)

  bf : ∀ n → Place.back n ▷ Place.front n ≈ id
  bf 0 = T.left-unit
  bf (suc n) = nested (swap² n) (lift² (bf n))

  -- Move the operation on the right wire of an adjacent pair to the
  -- left wire. Naturality gives the opposite direction first.
  slide-one : ∀ (f : End 1) → id {1} ⊗ f ▷ σ ≈ σ ▷ f ⊗ id {1}
  slide-one f = trans (sym T.left-unit)
    (trans (seq (sym inv) refl) (trans T.assoc (seq refl
      (trans (sym T.assoc) (trans (seq (sym forward) refl)
        (trans T.assoc (trans (seq refl inv) T.right-unit)))))))
    where
    inv = axiom (wire involution)

    unit-cross : cross 1 ≈ σ
    unit-cross = trans (seq T.tensor-id (axiom (wire (right σ)))) T.left-unit

    forward : f ⊗ id {1} ▷ σ ≈ σ ▷ id {1} ⊗ f
    forward = trans (seq refl (sym unit-cross))
      (trans (axiom (wire (natural f))) (seq unit-cross refl))

  -- The remaining wires, including the target, are idle.
  slide-padded : ∀ n (f : End 1) →
    id {1} ⊗ f ⊗ id {n} ▷ σ ⊗ id {n} ≈ σ ⊗ id {n} ▷ f ⊗ id {suc n}
  slide-padded n f =
    trans (seq (sym (axiom (wire (regroup (id {1}) f (id {n}))))) refl)
    (trans (sym T.interchange) (trans (par (slide-one f) refl)
    (trans T.interchange (seq refl
      (trans (axiom (wire (regroup f (id {1}) (id {n})))) (par refl T.tensor-id))))))

  -- Each stage brings the guard one wire nearer the front.
  slide-H : ∀ n → Place.Hguard n ▷ Place.front n ≈ Place.front n ▷ H ⊗ id {suc n}
  slide-H 0 = trans T.right-unit (sym T.left-unit)
  slide-H (suc n) = trans (sym T.assoc) (trans (seq lifted refl)
    (trans T.assoc (trans (seq refl (slide-padded (suc n) H)) (sym T.assoc))))
    where
    lifted : id {1} ⊗ Place.Hguard n ▷ id {1} ⊗ Place.front n ≈
             id {1} ⊗ Place.front n ▷ id {1} ⊗ H ⊗ id {suc n}
    lifted = trans (sym T.interchange) (trans (par refl (slide-H n)) T.interchange)

  move-H : ∀ n → Place.Hguard n ≈ Place.front n ▷ H ⊗ id {suc n} ▷ Place.back n
  move-H n = trans (sym T.right-unit) (trans (seq refl (sym (fb n)))
    (trans (sym T.assoc) (trans (seq (slide-H n) refl) T.assoc)))

  -- Full.With.routing supplies both lemmas in this encoding.
  record PlacementLemmas : Set where
    field
      orient : ∀ n → Place.Hguard n ▷ Place.reverse-CX n ▷ Place.Hguard n ≈
                       Place.front n ▷ Target.cz n ▷ Place.back n
      symmetry : ∀ n a → Place.front n ▷ Reference.controlled (suc n) (R a)
                          ≈ Reference.controlled (suc n) (R a) ▷ Place.front n

  layout-ok : PlacementLemmas → Routing.Obligations
  layout-ok ps = record
    { fb = fb ; bf = bf ; hh = axiom (ax hh)
    ; move-H = move-H ; orient = PlacementLemmas.orient ps
    ; symmetry = PlacementLemmas.symmetry ps }

  -- Explicit dependencies on earlier results, never a hypothesis of
  -- completeness. All conclusions below are derivations in QC itself.
  module Relative (coeff : Q.Coefficients)
                  (data₀ : Coeff.For.Data coeff Euler)
                  (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
    module J = Q.Semantics.I coeff
    module M = Q.Semantics.V coeff

    theorem3-33 : Prior.Admits → PlacementLemmas →
                  ∀ n u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u T.≈ λⁿ n v
    theorem3-33 prior routes n u v eq =
      T.trans (bridge u) (T.trans (transfer n u v reduced) (T.sym (bridge v)))
      where
      bridge = Routing.bridge (layout-ok routes) n
      transfer = Result.Theorem.Rotations.Transfer.theorem3-33 A neg half π S coeff Euler data₀ half-neg QC prior
      -- Both expansions are checked on matrices, independently of QC.
      same : ∀ w → λⁿ n w J.≃ Reference.controlled n w
      same w = M.trans (Matrices.With.ordered A neg half π S coeff Euler data₀ half-neg n w)
        (M.sym (Result.Theorem.Rotations.semantics A neg half π S coeff Euler data₀ half-neg n w))
      reduced = M.trans (M.sym (same u)) (M.trans eq (same v))
