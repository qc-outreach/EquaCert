{-# OPTIONS --safe --cubical-compatible #-}

-- Derive the three-wire CNOT identity from (z₂). The proof first
-- specialises the ordered two-control circuit at one full turn. Only
-- the one-control result is used to simplify the two inner rotations.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Link (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π hiding (phase ; z)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Placement A neg half π S using (front ; back ; Hguard ; reverse-CX)
open import Circuit.Delorme.Target A neg half π S using (last) renaming (cz to CZ)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; short)
open C using (id ; box ; _▷_ ; _⊗_)
import Circuit.Delorme.Angles as Angles
import Circuit.Delorme.First as First
import Circuit.Delorme.Three as Three
import Circuit.Delorme.Relabel as Relabel
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Coefficients as Coeff

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
            (ar : Angles.With.Arithmetic A neg half π S Euler)
            (full : half τ ≈θ π) where
  open Theory Euler using (module T ; module Prior ; ax ; wire ; hh ; z-period ; zₙ ; lift² ; swap² ; slide-padded)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ; right-unit)
  open First.With A neg half π S Euler coeff data₀ half-neg ar using
    (one ; module W₀ ; module L ; module K ; module S₀)
  open Three.With A neg half π S Euler using (s ; v ; y ; CZab ; CZat ; Premise ; derive)
  module B = W₀.B
  module Known = W₀.Certified one
  module D = Distance.With A neg half π S Euler

  private
    module MA = Monoid A
    open K.Data data₀ using (period ; inverse)
    t = half τ
    neg-t : neg t ≈θ π
    neg-t = MA.trans (MA.sym (MA.identityˡ _))
      (MA.trans (MA.∙-cong (MA.sym (MA.trans (MA.∙-cong MA.refl full) period)) MA.refl)
      (MA.trans (MA.assoc _ _ _) (MA.trans (MA.∙-cong MA.refl (inverse _)) (MA.identityʳ π))))

    single : ∀ a → a ≈θ π → λⁿ 1 (Z a) ≈ CZ 0
    single a eq = trans (Known.bridge (Z a)) (trans (Known.derive (B.axiom (B.zθ eq))) (sym S₀.cz₀))

    module New = Layout.Successor 1 (λⁿ 1)
    module Mid = Prior.Around (Hguard 1) (lift²
      (trans (sym T.interchange) (trans (par (axiom (ax hh)) left-unit) T.tensor-id)))
    module Last = Prior.Around (last 2) (L.hh-all 2)
    module Basis = Prior.Around (last 1) (L.hh-all 1)
    module Swap = Prior.Around s (swap² 0)

    up : End 2 → End 3
    up f = id {1} ⊗ f
    through : End 2 → End 3
    through f = Swap.wrap (up f)

    place : ∀ a → New.placed a ≈ through (λⁿ 1 a)
    place a = seq (trans (seq T.tensor-id refl) left-unit)
                  (seq refl (trans (seq refl T.tensor-id) right-unit))

    distribute : ∀ {f g : End 2} → through (f ▷ g) ≈ through f ▷ through g
    distribute = trans (Swap.exchange (trans (par (sym left-unit) refl) T.interchange))
                       (Swap.pair refl refl)

    fixed : ∀ {f g : End 3} → f ▷ f ≈ id → f ▷ g ≈ g ▷ f → f ▷ g ▷ f ≈ g
    fixed sq commute = trans (sym assoc) (trans (seq commute refl)
      (trans assoc (trans (seq refl sq) right-unit)))

    -- The new control's Hadamard passes the non-adjacent rotation.
    mid-pass : ∀ a → Mid.wrap (New.placed a) ≈ New.placed a
    mid-pass a = trans (Mid.exchange (place a))
      (trans (sym (Swap.pair moved (Swap.pair refl moved)))
        (trans (Swap.exchange (fixed (trans (sym T.interchange)
          (trans (par (axiom (ax hh)) left-unit) T.tensor-id)) (T.commute H (λⁿ 1 a)))) (sym (place a))))
      where
      moved : Swap.wrap (H ⊗ id {2}) ≈ Hguard 1
      moved = trans (Swap.exchange (sym down)) (Swap.twice (Hguard 1))
        where
        down : Swap.wrap (Hguard 1) ≈ H ⊗ id {2}
        down = trans (seq refl (slide-padded 1 H)) (Swap.remove _)

    middle : Mid.wrap v ≈ up (CZ 0)
    middle = trans (seq refl (sym T.interchange)) (trans (sym T.interchange)
      (par (trans (seq refl left-unit) left-unit) D.local-cz))

    -- Conjugating both upward CXs by the guard Hadamard gives two CZs.
    inside : New.rotation τ ≈ New.placed (R t) ▷ up (CZ 0) ▷ New.placed (R (neg t)) ▷ up (CZ 0)
    inside = seq refl (trans (seq refl (trans (seq refl (sym assoc)) (sym assoc)))
                              (Mid.pair middle (Mid.pair (mid-pass (R (neg t))) middle)))

    rightmost : Last.wrap (up (CZ 0)) ≈ y
    rightmost = trans (seq refl (sym T.interchange))
      (trans (sym T.interchange) (par (trans (seq refl left-unit) left-unit) (Basis.twice CX)))

    -- Rotate the far target through its two-wire basis change.
    target : ∀ f → Last.wrap (through f) ≈ through (Basis.wrap f)
    target f = trans (sym (Swap.pair unchanged (Swap.pair refl unchanged)))
      (Swap.exchange (trans (seq refl (sym T.interchange))
        (trans (sym T.interchange) (par (trans (seq refl left-unit) left-unit) refl))))
      where
      unchanged : Swap.wrap (last 2) ≈ last 2
      unchanged = trans (Swap.exchange align) (trans (fixed (swap² 0) (T.commute σ H)) (sym align))
        where
        align : last 2 ≈ id {2} ⊗ H
        align = trans (sym (axiom (wire (regroup (id {1}) (id {1}) H)))) (par T.tensor-id refl)

    phase : Angle → End 3
    phase a = short (Z a) ⊗ id {2}

    move-phase : ∀ a → through (compile 1 (P a)) ≈ phase a
    move-phase a = trans (seq refl (slide-padded 1 (short (Z a)))) (Swap.remove _)

    z : ∀ a → a ≈θ π → Basis.wrap (compile 1 (X a)) ≈ CZ 0
    z a eq = trans (Known.basis a) (trans (Known.derive (B.axiom (B.zθ eq))) (sym S₀.cz₀))

    convert : ∀ a {f} → Basis.wrap (compile 1 (R a)) ≈ f →
              Last.wrap (New.placed (R a)) ≈ through f
    convert a h = trans (Last.exchange (trans (place (R a))
      (Swap.exchange (par refl (Known.bridge (R a)))))) (trans (target (compile 1 (R a))) (Swap.exchange (par refl h)))

    positive : Last.wrap (New.placed (R t)) ≈ CZat ▷ phase (neg (half t))
    positive = trans (convert t (trans (Basis.exchange (trans (Known.derive
        (B.trans (B.axiom (B.expand t)) (B.sym (B.axiom (B.central (x t) _)))))
        (W₀.D.equal (Code.seq 1 (X t) (P (neg (half t))))))) (Basis.pair (z t full) (L.fix-all 1 _))))
        (trans distribute (seq refl (move-phase _)))

    negative : Last.wrap (New.placed (R (neg t))) ≈ phase (neg (half (neg t))) ▷ CZat
    negative = trans (convert (neg t) (trans (Basis.exchange (trans
        (Known.derive (B.axiom (B.expand (neg t)))) (W₀.D.equal (Code.seq 1 (P (neg (half (neg t)))) (X (neg t))))))
        (Basis.pair (L.fix-all 1 _) (z (neg t) neg-t))))
        (trans distribute (seq (move-phase _) refl))

    annihilate : phase (neg (half t)) ▷ phase (neg (half (neg t))) ≈ id
    annihilate = trans (sym T.interchange) (trans (par eq left-unit) T.tensor-id)
      where
      module P₀ = Angles.With.Proof A neg half π S Euler period ar
      sum-zero = MA.trans (MA.∙-cong (MA.sym (half-neg t)) MA.refl) (inverse (half (neg t)))
      eq = trans (P₀.z-add _ _) (trans (P₀.z-label (MA.trans sum-zero (MA.sym period)))
                                      (axiom (ax z-period)))

    clear : (CZat ▷ phase (neg (half t))) ▷ y ▷ (phase (neg (half (neg t))) ▷ CZat) ▷ y ≈
            CZat ▷ y ▷ CZat ▷ y
    clear = trans assoc (seq refl (trans (sym assoc)
      (trans (seq (T.commute (short (Z _)) CX) refl)
        (trans assoc (seq refl (trans (seq refl assoc) (trans (sym assoc)
          (trans (seq annihilate refl) left-unit))))))))

    full-turn : λⁿ 2 (Z τ) ≈ CZab ▷ CZat ▷ y ▷ CZat ▷ y
    full-turn = seq (par (single t full) refl)
      (trans (Last.exchange inside) (trans (Last.pair positive (Last.pair rightmost
        (Last.pair negative rightmost))) clear))

  from-z₂ : Premise
  from-z₂ = trans (sym full-turn) (axiom (ax (zₙ 0)))

  link : D.Bridge
  link = Relabel.With.bridge A neg half π S Euler (derive from-z₂)
