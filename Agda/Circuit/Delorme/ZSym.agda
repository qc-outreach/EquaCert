{-# OPTIONS --safe --cubical-compatible #-}

-- Cyclic symmetry of a controlled Z phase. First rotate the control
-- bank, then exchange the two endpoints. The latter preserves the
-- parity phase and exchanges the two ordinary half phases.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.ZSym (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; Z ; R)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx ; guardZ ; pad)
open C using (id ; _⊗_ ; _▷_)
open import Circuit.Delorme.Thesis A neg half π S using
  (module Theory ; σ ; CX ; cross ; natural ; right)
open import Circuit.Delorme.Placement A neg half π S using (front)
open import Circuit.Delorme.Target A neg half π S using (last)
open import Circuit.Delorme.Reference A neg half π S using (controlled)
import Circuit.Delorme.Distance A neg half π S as Distance
import Circuit.Delorme.Guard A neg half π S as Guard
import Circuit.Delorme.Commute A neg half π S as Commute
import Circuit.Delorme.Two A neg half π S as Two
import Circuit.Delorme.Stage A neg half π S as Stage

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge Euler) where
  open Theory Euler using (module T ; wire ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ;
                right-unit ; interchange ; tensor-id)
  open Guard.With Euler link using (up ; _∥_ ; change ; product ; lift ; pad-cong ;
                                   pad-up ; pad-pair ; pad-top ; cx-guard ; module Route)
  open Distance.With Euler using (go-back ; back-go ; disjoint)
  open Distance using (return-wire)
  open Two.With Euler using (D ; turn ; σ²)
  open Commute.With Euler link using (Plain ; module Conj ; cx-square)
  open Stage.With Euler using (Certified)

  Symmetry Rotation : ℕ → Set
  Symmetry n = ∀ a → cross n ∥ compile n (Z a)
  Rotation n = ∀ a → front n ∥ controlled (suc n) (R a)

  -- The final factor of front is the same swap as in cross, with
  -- one more idle wire on the right.
  front-pad : ∀ n → front n ≈ pad n (cross n)
  front-pad 0 = sym tensor-id
  front-pad (suc n) = sym (trans (pad-pair (suc n) _ _)
    (seq (trans (pad-up n (cross n)) (par refl (sym (front-pad n)))) (edge n)))
    where
    edge : ∀ m → pad (suc m) (σ ⊗ id {m}) ≈ σ ⊗ id {suc m}
    edge 0 = par (axiom (wire (right σ))) refl
    edge (suc m) = pad-top m

  front-last : ∀ n → front n ∥ last (suc n)
  front-last 0 = trans left-unit (sym right-unit)
  front-last (suc n) = sym (product (lift (sym (front-last n))) (disjoint σ (last n)))

  module At (n : ℕ) where
    F = up (cross n)
    B = up (return-wire n)
    fb = lift² (go-back n)
    bf = lift² (back-go n)

    -- The same wire permutation implements every endpoint gate.
    endpoints : End 2 → End (suc (suc n))
    endpoints f = F ▷ f ⊗ id {n} ▷ B

    P = endpoints σ
    reverse = endpoints D

    exchange : ∀ {f g} → f ≈ g → endpoints f ≈ endpoints g
    exchange e = seq refl (seq (par e refl) refl)

    pair : ∀ {a b f g} → endpoints a ≈ f → endpoints b ≈ g → endpoints (a ▷ b) ≈ f ▷ g
    pair {a} {b} p q = trans (sym merge) (seq p q)
      where
      remove : ∀ t → B ▷ F ▷ t ≈ t
      remove t = trans (sym assoc) (trans (seq bf refl) left-unit)
      merge : endpoints a ▷ endpoints b ≈ endpoints (a ▷ b)
      merge = trans assoc (seq refl (trans assoc
        (trans (seq refl (remove _)) (trans (sym assoc)
          (seq (trans (sym interchange) (par refl left-unit)) refl)))))

    P² : P ▷ P ≈ id
    P² = trans (sym (pair refl refl)) (trans (exchange σ²)
      (trans (seq refl (trans (seq tensor-id refl) left-unit)) fb))

    module Swap = Conj P P²
    module Down = Conj (cx n) (cx-square n)

    routed : endpoints CX ≈ cx n
    routed = sym (Route.by-target n)

    -- Transport the two-wire identities of Two.agda to the endpoints.
    exchange-cx : Swap.wrap (cx n) ≈ reverse
    exchange-cx = trans (sym (pair refl (pair routed refl))) (exchange turn)

    cdc : Down.wrap reverse ≈ P
    cdc = sym (pair routed (pair refl routed))

    -- Naturality factors a cycle of all the wires as a cycle on the
    -- first n+1 wires followed by the transposition of the endpoints.
    cycle : cross (suc n) ≈ front n ▷ P
    cycle = sym (trans (seq (front-pad n) (sym assoc)) (trans (sym assoc)
      (trans (seq (axiom (wire (natural (cross n)))) refl)
        (trans assoc (trans (seq refl fb) right-unit)))))

    module From (smaller : Symmetry n) where
      -- The crossing identity with the inverse wire map.
      backward : ∀ a → return-wire (suc n) ▷ guardZ n a ≈
                       up (compile n (Z a)) ▷ return-wire (suc n)
      backward a = trans (sym right-unit)
        (trans (seq refl (sym (go-back (suc n))))
        (trans assoc (trans (seq refl (sym assoc))
        (trans (seq refl (seq (axiom (wire (natural (compile n (Z a))))) refl))
        (trans (seq refl assoc) (trans (sym assoc)
          (trans (seq (back-go (suc n)) refl) left-unit)))))))

      swap-guard : ∀ a → Swap.wrap (guardZ n a) ≈ up (compile n (Z a))
      swap-guard a = trans (sym assoc) (trans (seq moved refl)
        (trans assoc (trans (seq refl P²) right-unit)))
        where
        moved : P ▷ guardZ n a ≈ up (compile n (Z a)) ▷ P
        moved = trans assoc (trans (seq refl (backward a))
                (trans (sym assoc) (trans (seq (lift (smaller a)) refl) assoc)))

      swap-phase : ∀ a → Swap.wrap (up (compile n (Z a))) ≈ guardZ n a
      swap-phase a = trans (Swap.exchange (sym (swap-guard a))) (Swap.twice _)

      -- Reversing CX exchanges its control and target. The guard law
      -- therefore fixes the phase on the opposite bank as well.
      reverse-fixes : ∀ a → reverse ▷ up (compile n (Z a)) ▷ reverse ≈ up (compile n (Z a))
      reverse-fixes a = trans (sym (Swap.pair exchange-cx (Swap.pair (swap-guard a) exchange-cx)))
        (trans (Swap.exchange (Down.fixed (sym (cx-guard n a)))) (swap-guard a))

      swap-parity : ∀ a → Swap.wrap (Down.wrap (up (compile n (Z a)))) ≈
                          Down.wrap (up (compile n (Z a)))
      swap-parity a = trans (sym (Down.pair cdc (Down.pair refl cdc)))
                            (Down.exchange (reverse-fixes a))

      swap-z : Plain n → ∀ a → P ∥ compile (suc n) (Z a)
      swap-z plain a = trans (sym right-unit) (trans (seq refl (sym P²))
        (trans assoc (trans (seq refl (sym assoc))
          (trans (sym assoc) (seq invariant refl)))))
        where
        t = half a
        invariant : Swap.wrap (compile (suc n) (Z a)) ≈ compile (suc n) (Z a)
        invariant = trans (Swap.pair (swap-guard t)
                         (Swap.pair (swap-phase t) (swap-parity (neg t))))
                         (trans (sym assoc) (trans (seq (plain t (Z t)) refl) assoc))

      front-phase : ∀ a → front n ∥ guardZ n a
      front-phase a = change (front-pad n) refl
        (trans (sym (pad-pair n _ _)) (trans (pad-cong n (smaller a)) (pad-pair n _ _)))

      -- In the rotation spelling the action on the control bank is
      -- explicit, and the two changes of basis miss the bank entirely.
      front-z : Certified n → Certified (suc n) → Rotation n →
                ∀ a → front n ∥ compile (suc n) (Z a)
      front-z prior next rotation a =
        change refl (sym (Certified.reference next (Z a)))
          (product phase (product (front-last n) (product (rotation a) (front-last n))))
        where
        phase : front n ∥ pad n (controlled n (Z (half a)))
        phase = change refl (pad-cong n (Certified.reference prior (Z (half a))))
                       (front-phase (half a))

  step : ∀ n → Certified n → Certified (suc n) → Symmetry n → Plain n →
         Rotation n → Symmetry (suc n)
  step n prior next smaller plain rotation a =
    change (At.cycle n) refl
      (sym (product (sym (Proof.front-z prior next rotation a)) (sym (Proof.swap-z plain a))))
    where module Proof = At.From n smaller
