{-# OPTIONS --safe --cubical-compatible #-}

-- Restrict a target phase to the sectors where the common control
-- register is disabled. On those sectors the controlled X acts trivially.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Restrict (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; X ; Z)
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile)
open C using (id ; _▷_)
import Circuit.Delorme.Distance A neg half π S as Distance
import Circuit.Delorme.Guard A neg half π S as Guard
import Circuit.Delorme.Commute A neg half π S as Commute
import Circuit.Delorme.Stage A neg half π S as Stage
import Circuit.Delorme.Derivation A neg half π S as Derivation
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Sectors A neg half π S as Sectors
import Circuit.Delorme.Plain A neg half π S as Plain
open Plain using (plain)

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge Euler)
            (coeff : Q.Coefficients) (data₀ : Coeff.For.Data coeff Euler) where
  open Theory Euler using (module T ; lift²)
  open T using (_≈_ ; refl ; seq ; trans ; sym ; assoc ; left-unit ; right-unit)
  open Guard.With Euler link using (up ; _∥_ ; change ; product ; lift ; push)
  open Commute.With Euler link using (left)
  open Stage.With Euler using (module B ; module D ; Certified)
  open Derivation.At using (read)
  open Coeff.For.Build coeff Euler data₀ using (comm)
  open Coeff.For.Data data₀ using (inverse)
  module Sector = Sectors.With Euler coeff data₀
  module Phase = Plain.With Euler link
  module M = Monoid A

  Restricted : ℕ → Set
  Restricted n = ∀ a b → (plain n a ▷ compile n (Z (neg a))) ∥ compile n (X b)

  zero : Certified 0 → Restricted 0
  zero cert a b = change erase refl (trans left-unit (sym right-unit))
    where
    erase : plain 0 a ▷ compile 0 (Z (neg a)) ≈ id
    erase = Certified.derive cert (B.trans (B.axiom (B.z+ a (neg a)))
      (B.trans (B.axiom (B.zθ (inverse a))) (B.axiom B.z₀)))

  z-z : ∀ {n} → Certified n → ∀ a t → compile n (Z a) ∥ compile n (Z t)
  z-z {n} cert a t = trans (sym (D.equal (Code.seq n (Z a) (Z t))))
    (trans (Certified.derive cert (B.trans (B.axiom (B.z+ a t))
             (B.trans (B.axiom (B.zθ (comm a t))) (B.sym (B.axiom (B.z+ t a))))))
           (D.equal (Code.seq n (Z t) (Z a))))

  module At (base : Certified 0) (n : ℕ) (cert : Certified n) (slice : D.Slice n) (previous : Restricted n) where
    open Certified cert using (derive)
    open D.Slice slice using (gu ; zz)

    -- First exclude the active part of the old control bank, irrespective
    -- of the new control. The induction hypothesis covers both X factors.
    before : Angle → End (suc (suc n))
    before a = up (plain n a ▷ compile n (Z (neg a)))

    on-guard : ∀ a t → before a ∥ read n (G t)
    on-guard a t = change (sym push) refl
      (left (Phase.last-pad n a (compile n (Z t))) (gu t (Z (neg a))))

    on-X : ∀ a b → before a ∥ read n (U (X b))
    on-X a b = lift (previous a b)

    -- The second factor is supported where all earlier controls are
    -- enabled and the new control is disabled. Apply the two-sector lemma.
    extra : Angle → End (suc (suc n))
    extra a = read n (U (Z a)) ▷ compile (suc n) (Z (neg a))

    extra-pass : ∀ a b → extra a ∥ compile (suc n) (X b)
    extra-pass a b = D.AtR.transfer n {Lower = B._≈_}
      (D.lift-step n slice derive) derive (Sector.commute a b)

    -- The two restrictions meet in opposite phases on the old bank.
    combine : ∀ a → before a ▷ extra a ≈ plain (suc n) a ▷ compile (suc n) (Z (neg a))
    combine a = trans (seq (sym push) refl) (trans assoc
      (seq refl (trans (sym assoc) (trans (seq (lift² cancel) refl) left-unit))))
      where
      cancel : compile n (Z (neg a)) ▷ compile n (Z a) ≈ id
      cancel = trans (sym (D.equal (Code.seq n (Z (neg a)) (Z a))))
        (trans (derive (B.trans (B.axiom (B.z+ (neg a) a))
                 (B.trans (B.axiom (B.zθ (M.trans (comm (neg a) a) (inverse a)))) (B.axiom B.z₀))))
               (D.equal (Code.unit n)))

    on-Z : ∀ a t → before a ∥ read n (U (Z t))
    on-Z a t = lift (left (Phase.diagonal (z-z base) n a t) (z-z cert (neg a) t))

    on-parity : ∀ a t → before a ∥ read n (V (Z t))
    on-parity a t = change (sym push) refl
      (left (Phase.parity n a t) (sym (zz t (neg a))))

    on-cz : ∀ a → before a ∥ compile (suc n) (Z π)
    on-cz a = product (on-guard a (half π))
                 (product (on-Z a (half π)) (on-parity a (neg (half π))))

    before-pass : ∀ a b → before a ∥ compile (suc n) (X b)
    before-pass a b = product (on-guard a (half b)) (product (on-X a (half b))
      (product (on-cz a) (product (on-X a (neg (half b))) (on-cz a))))

    result : Restricted (suc n)
    result a b = change (sym (combine a)) refl (left (before-pass a b) (extra-pass a b))

  step : Certified 0 → ∀ n → Certified n → D.Slice n → Restricted n → Restricted (suc n)
  step = At.result
