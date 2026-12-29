{-# OPTIONS --safe --cubical-compatible #-}

-- The control and target of a distant CX are disjoint from every
-- operation on the intervening wires. In particular a controlled scalar
-- on those wires commutes past CX without a new axiom.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Scalar (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (suc)
open import Circuit.Delorme.Language A neg half π using (Angle ; P ; Z)
open import Circuit.Delorme.Step A neg half π using (U ; V)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; natural ; cross ; CX)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx ; pad)
open C using (id ; _▷_ ; _⊗_)
import Circuit.Delorme.Derivation as Derivation
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Local as Local

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge A neg half π S Euler) where
  open Theory Euler using (module T ; wire ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange)
  open Derivation.At A neg half π S using (read)
  open Local.With A neg half π S Euler using (cx² ; scalar₀)
  module D = Distance.With A neg half π S Euler
  module Route = D.Proof link cx²

  private
    -- Moving the target next to the control makes disjointness explicit.
    slide : ∀ {i} (q m f b a k : End i) →
            f ▷ b ≈ id → b ▷ f ≈ id → q ≈ f ▷ a ▷ b →
            m ▷ f ≈ f ▷ k → k ▷ a ≈ a ▷ k → q ▷ m ≈ m ▷ q
    slide q m f b a k fb bf routed naturality commute =
      trans (sym right-unit) (trans (seq refl (sym fb))
      (trans (sym assoc) (trans (seq moved refl) (trans assoc
        (trans (seq refl fb) right-unit)))))
      where
        through : q ▷ f ≈ f ▷ a
        through = trans (seq routed refl)
          (trans assoc (seq refl (trans assoc (trans (seq refl bf) right-unit))))

        moved : (q ▷ m) ▷ f ≈ (m ▷ q) ▷ f
        moved = trans assoc (trans (seq refl naturality)
          (trans (sym assoc) (trans (seq through refl)
          (trans assoc (trans (seq refl (sym commute))
          (trans (sym assoc) (trans (seq (sym naturality) refl)
          (trans assoc (trans (seq refl (sym through)) (sym assoc))))))))))

  middle : ∀ n (g : End (suc n)) →
    cx (suc n) ▷ id {1} ⊗ pad n g ≈ id {1} ⊗ pad n g ▷ cx (suc n)
  middle n g = slide (cx m) (id {1} ⊗ pad n g) (id {1} ⊗ cross m)
    (id {1} ⊗ Distance.return-wire A neg half π S m) (CX ⊗ id {m}) (id {1} ⊗ id {1} ⊗ g)
    (lift² (D.go-back m)) (lift² (D.back-go m)) (Route.by-target m)
    (trans (sym interchange) (trans (par refl (axiom (wire (natural g)))) interchange))
    (D.disjoint CX g)
    where m = suc n

  scalar : ∀ n a → read n (V (P a)) ≈ read n (U (P a))
  scalar 0 = scalar₀
  scalar (suc n) a = trans (sym assoc)
    (trans (seq (middle n (compile n (Z a))) refl)
      (trans assoc (trans (seq refl (Route.distant n)) right-unit)))
