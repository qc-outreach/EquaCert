{-# OPTIONS --safe --cubical-compatible #-}

-- Replace a two-wire CZ echo by the all-controls Z(π) echo. Each
-- of the three phase factors differs by an operation commuting with
-- the controlled X. Keep these differences on the left, then cancel.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Echo (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
import Data.Nat.Properties
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; X ; Z)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory)
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; cx ; short ; guardZ)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Distance as Dist
import Circuit.Delorme.Guard as Guard
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.Stage as Stage
import Circuit.Delorme.Commute as Comm
import Circuit.Delorme.Plain as Plain

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Dist.With.Bridge A neg half π S Euler)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler) where
  open Theory Euler using (module T ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; assoc ; left-unit ; right-unit)
  open Stage.With A neg half π S Euler using (Certified ; module L ; module B ; module D)
  open Guard.With A neg half π S Euler link using
    (up ; push ; product ; lift ; change ; _∥_ ; cx-guard ; pad-cong ; pad-pair)
  open Comm.With A neg half π S Euler link using (module Conj ; left)
  open Plain A neg half π S using (plain)
  open Plain.With A neg half π S Euler link using (cz-phase ; last-pad ; parity)
  module K = Coeff.For A neg half π S coeff Euler
  module Build = K.Build data₀

  private
    variable
      i : ℕ
      e f g k h d r x : End i

    insert : e ≈ d ▷ k → f ≈ r ▷ h → k ∥ r → e ▷ f ≈ (d ▷ r) ▷ (k ▷ h)
    insert p q m = trans (seq p q) (trans assoc
      (trans (seq refl (trans (sym assoc) (trans (seq m refl) assoc))) (sym assoc)))

    drop : f ▷ g ≈ id → e ≈ (e ▷ f) ▷ g
    drop inv = sym (trans assoc (trans (seq refl inv) right-unit))

    -- If e and k are involutions and ek commutes with x then their
    -- conjugations of x coincide. This does not assume e and k commute.
    compare : e ▷ e ≈ id → k ▷ k ≈ id → (e ▷ k) ∥ x → e ▷ x ▷ e ≈ k ▷ x ▷ k
    compare {e = e} {k} {x} ee kk pass =
      trans (seq refl (seq refl (sym (trans assoc (trans (seq refl kk) right-unit)))))
      (trans (seq refl (sym assoc))
        (trans (seq refl (seq (sym pass) refl))
          (trans (seq refl assoc) (trans (sym assoc)
            (seq (trans (sym assoc) (trans (seq ee refl) left-unit)) refl)))))

  module Case (n : ℕ) (cert : Certified n) (slice : D.Slice n)
              (restrict : ∀ a b → (plain n a ▷ compile n (Z (neg a))) ∥ compile n (X b)) where
    open Certified cert using (derive)
    open D.Slice slice
    module N = Conj (cx n) cx²
    module H = Conj (last (suc n)) (L.hh-all (suc n))

    -- Lifting the word derivation uses the current slice alone.
    -- In particular, it does not depend on the echo being proved.
    next : ∀ {u v} → u B.≈ v → compile (suc n) u ≈ compile (suc n) v
    next p = D.AtR.transfer n {Lower = B._≈_}
      (D.lift-step n slice derive) derive (Build.Proof.step p)

    t = half π
    Zπ = compile (suc n) (Z π)
    involution : Zπ ▷ Zπ ≈ id
    involution = trans (sym (D.equal (Code.seq (suc n) (Z π) (Z π))))
      (trans (next (B.trans (B.axiom (B.z+ π π)) (B.trans
        (B.axiom (B.zθ (K.Data.period data₀))) (B.axiom B.z₀)))) (D.equal (Code.unit (suc n))))

    cancel : ∀ a → compile n (Z (neg a)) ▷ compile n (Z a) ≈ id
    cancel a = trans (sym (D.equal (Code.seq n (Z (neg a)) (Z a))))
      (trans (derive (B.trans (B.axiom (B.z+ (neg a) a))
        (B.trans (B.axiom (B.zθ inv)) (B.axiom B.z₀)))) (D.equal (Code.unit n)))
      where inv = Monoid.trans A (Build.comm (neg a) a) (K.Data.inverse data₀ a)

    G U V Δ : Angle → End (suc (suc n))
    G = guardZ n
    U a = up (compile n (Z a))
    V a = N.wrap (U a)
    Δ a = plain (suc n) a ▷ U (neg a)
    head = short (Z t) ⊗ id {suc n}
    Δg = head ▷ G (neg t)
    Δv = N.wrap (Δ (neg t))

    expand-g : head ≈ Δg ▷ G t
    expand-g = drop (trans (sym (pad-pair n _ _)) (trans (pad-cong n (cancel t)) padded))
      where
      padded : Code.pad n id ≈ id
      padded = D.pad-unit (Data.Nat.Properties.+-comm (suc n) 1) refl

    expand-u : ∀ a → plain (suc n) a ≈ Δ a ▷ U a
    expand-u a = drop (trans push (trans (par refl (cancel a)) T.tensor-id))

    expand-v : N.wrap (plain (suc n) (neg t)) ≈ Δv ▷ V (neg t)
    expand-v = trans (N.exchange (expand-u (neg t))) (N.pair refl refl)

    guard : ∀ a → G t ∥ Δ a
    guard a = product (sym (last-pad n a _)) (sym (gu t (Z (neg a))))

    move : U t ∥ Δv
    move = N.reflect (change refl (N.twice (Δ (neg t)))
      (product (sym (parity n (neg t) t)) (zz t (neg (neg t)))))

    difference : cz n ≈ (Δg ▷ (Δ t ▷ Δv)) ▷ Zπ
    difference = trans (cz-phase n)
      (insert expand-g (insert (expand-u t) expand-v move)
        (product (guard t) (product across (product (guard (neg t)) across))))
      where across = sym (cx-guard n t)

    echo : ∀ b → cz n ▷ up (compile n (X b)) ▷ cz n ≈
                 Zπ ▷ up (compile n (X b)) ▷ Zπ
    echo b = compare (H.square cx²) involution (change reduce refl (left gpass
      (left (up-pass t) (N.reflect (change (N.twice _) (vx b) (up-pass (neg t)))))))
      where
      reduce : cz n ▷ Zπ ≈ Δg ▷ (Δ t ▷ Δv)
      reduce = trans (seq difference refl) (trans assoc (trans (seq refl involution) right-unit))
      gpass : Δg ∥ up (compile n (X b))
      gpass = left (T.commute _ _) (sym (gu (neg t) (X b)))
      up-pass : ∀ a → Δ a ∥ up (compile n (X b))
      up-pass a = change push refl (lift (restrict a b))

  echo = Case.echo
