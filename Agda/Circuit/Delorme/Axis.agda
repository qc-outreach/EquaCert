{-# OPTIONS --safe --cubical-compatible #-}

-- An additional CX fixes the X-axis action on the shared target.
-- Work in the Z basis. The three-wire relation accounts for the two
-- parity CXs inside each recursive expansion of Z.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Axis (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (ℕ ; suc)
open import Circuit.Delorme.Language A neg half π using (Angle ; X ; Z ; P)
open import Circuit.Delorme.Step A neg half π using (U ; V)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Three as Three
import Circuit.Delorme.Two as Two
import Circuit.Delorme.Relabel as Relabel
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Scalar as Scalar
import Circuit.Delorme.Local as Local
import Circuit.Delorme.Derivation as Derivation

private
  up : ∀ {n} → End n → End (suc n)
  up f = id {1} ⊗ f

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (triangle : Three.With.Premise A neg half π S Euler) where
  open Theory Euler using (module T ; module Prior ; wire ; slide-padded ; lift² ; swap²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange ; tensor-id)
  open Derivation.At A neg half π S using (read)
  open Local.With A neg half π S Euler using (cx² ; hh-all ; fix-all ; module Had)
  module D = Distance.With A neg half π S Euler
  private
    link = Relabel.With.bridge A neg half π S Euler (Three.With.derive A neg half π S Euler triangle)
    module Route = D.Proof link cx²
    module Phase = Scalar.With A neg half π S Euler link

    variable
      m n : ℕ
      f g r t : End n

    infix 4 _∥_
    _∥_ : End n → End n → Set
    f ∥ g = f ▷ g ≈ g ▷ f

    change : f ≈ r → g ≈ t → r ∥ t → f ∥ g
    change p q e = trans (seq p q) (trans e (seq (sym q) (sym p)))

    product : f ∥ g → f ∥ r → f ∥ (g ▷ r)
    product p q = trans (sym assoc) (trans (seq p refl)
                  (trans assoc (trans (seq refl q) (sym assoc))))

    push : up f ▷ up g ≈ up (f ▷ g)
    push = trans (sym interchange) (par left-unit refl)

    push₃ : up f ▷ up g ▷ up r ≈ up (f ▷ g ▷ r)
    push₃ = trans (seq refl push) push

    lift : f ∥ g → up f ∥ up g
    lift p = trans push (trans (par refl p) (sym push))

    module Conj (k : End n) (kk : k ▷ k ≈ id) where
      open Prior.Around k kk public

      commute : ∀ {u} → wrap u ≈ u → k ∥ u
      commute p = trans (sym right-unit) (trans (seq refl (sym kk))
        (trans assoc (trans (seq refl (sym assoc))
          (trans (sym assoc) (seq p refl)))))

      fixed : ∀ {u} → k ∥ u → wrap u ≈ u
      fixed p = trans (sym assoc) (trans (seq p refl)
        (trans assoc (trans (seq refl kk) right-unit)))

      send : ∀ {u v a b} → wrap u ≈ a → wrap v ≈ b → u ∥ v → a ∥ b
      send p q e = trans (sym (pair p q)) (trans (exchange e) (pair q p))

      -- Conjugate only one of the two arguments.
      shift : ∀ {u v} → wrap u ∥ v → u ∥ wrap v
      shift {u} p = send (twice u) refl p

    square : ∀ n → cx n ▷ cx n ≈ id
    square 0 = cx²
    square (suc n) = Route.distant n

    cz² : ∀ n → cz n ▷ cz n ≈ id
    cz² n = trans (sym (D₀.pair refl refl)) (trans (D₀.exchange (square n))
      (trans (seq refl left-unit) (hh-all _)))
      where module D₀ = Prior.Around (last (suc n)) (hh-all _)

    -- Move the target to immediately after the leading control.
    slide : ∀ n → last n ▷ cross n ≈ cross n ▷ H ⊗ id {n}
    slide 0 = trans right-unit (sym (trans left-unit (axiom (wire (right H)))))
    slide (suc n) = trans (sym assoc) (trans (seq step refl)
      (trans assoc (trans (seq refl (slide-padded n H)) (sym assoc))))
      where
        step : up (last n) ▷ up (cross n) ≈ up (cross n) ▷ up (H ⊗ id {n})
        step = trans (sym interchange) (trans (par refl (slide n)) interchange)

    -- Moving the new control one wire down preserves the spectator Hs.
    move : ∀ n → (σ ⊗ id {suc n}) ▷ up (cz n) ▷ (σ ⊗ id {suc n}) ≈ cz (suc n)
    move n = trans (Swap.exchange (sym push₃))
      (Swap.pair same (Swap.pair (sym (Route.by-control n)) same))
      where
        module Swap = Conj (σ ⊗ id {suc n}) (swap² n)
        same : Swap.wrap (up (last (suc n))) ≈ last (suc (suc n))
        same = Swap.fixed (sym (D.disjoint σ (last n)))

    -- The proof on three adjacent wires is stable under adding idle
    -- wires after it and routing the third wire to the end.
    module RouteTarget (n : ℕ) where
      F = up (cross n)
      B = up (Distance.return-wire A neg half π S n)
      fb = lift² (D.go-back n)
      bf = lift² (D.back-go n)

      route : End 2 → End (suc (suc n))
      route u = F ▷ (u ⊗ id {n}) ▷ B

      pair : ∀ {u v i j} → route u ≈ i → route v ≈ j → route (u ▷ v) ≈ i ▷ j
      pair {u} {v} p q = trans (seq refl (seq expanded refl)) (trans (sym merged) (seq p q))
        where
          expanded : (u ▷ v) ⊗ id {n} ≈ (u ⊗ id {n}) ▷ (v ⊗ id {n})
          expanded = trans (par refl (sym left-unit)) interchange
          merged : route u ▷ route v ≈ F ▷ ((u ⊗ id {n}) ▷ (v ⊗ id {n})) ▷ B
          merged = trans assoc (seq refl (trans assoc (trans
            (seq refl (trans (sym assoc) (trans (seq bf refl) left-unit))) (sym assoc))))

      target-H : route (last 1) ≈ last (suc n)
      target-H = trans (seq refl (seq group refl))
        (trans (sym assoc) (trans (seq (sym lifted) refl)
          (trans assoc (trans (seq refl fb) right-unit))))
        where
          group : last 1 ⊗ id {n} ≈ up (H ⊗ id {n})
          group = axiom (wire (regroup (id {1}) H (id {n})))
          lifted : last (suc n) ▷ F ≈ F ▷ up (H ⊗ id {n})
          lifted = trans (sym interchange) (trans (par refl (slide n)) interchange)

      target-CZ : route (cz 0) ≈ cz n
      target-CZ = pair target-H (pair (sym (Route.by-target n)) target-H)

      wide : End 3 → End (suc (suc (suc n)))
      wide u = up F ▷ (u ⊗ id {n}) ▷ up B

      wide-pair : ∀ {u v i j} → wide u ≈ i → wide v ≈ j → wide (u ▷ v) ≈ i ▷ j
      wide-pair {u} {v} p q = trans (seq refl (seq expanded refl)) (trans (sym merged) (seq p q))
        where
          expanded : (u ▷ v) ⊗ id {n} ≈ (u ⊗ id {n}) ▷ (v ⊗ id {n})
          expanded = trans (par refl (sym left-unit)) interchange
          merged : wide u ▷ wide v ≈ up F ▷ ((u ⊗ id {n}) ▷ (v ⊗ id {n})) ▷ up B
          merged = trans assoc (seq refl (trans assoc (trans
            (seq refl (trans (sym assoc) (trans (seq (lift² bf) refl) left-unit))) (sym assoc))))

      wide-on : ∀ u → wide (u ⊗ id {1}) ≈ u ⊗ id {suc n}
      wide-on u = trans (seq refl (seq group refl)) (trans (sym assoc)
        (trans (seq (D.disjoint u (cross n)) refl)
        (trans assoc (trans (seq refl (lift² fb)) right-unit))))
        where
          group : (u ⊗ id {1}) ⊗ id {n} ≈ u ⊗ id {suc n}
          group = trans (axiom (wire (regroup u (id {1}) (id {n})))) (par refl tensor-id)

      wide-up : ∀ u → wide (up u) ≈ up (route u)
      wide-up u = trans (seq refl (seq (axiom (wire (regroup (id {1}) u (id {n})))) refl)) push₃

      Y P₀ A₀ : End (suc (suc (suc n)))
      Y = up (cx n)
      P₀ = cz 0 ⊗ id {suc n}
      A₀ = cz (suc n)

      module Three₀ = Three.With A neg half π S Euler
      wy : wide Three₀.y ≈ Y
      wy = trans (wide-up CX) (par refl (sym (Route.by-target n)))

      wa : wide Three₀.CZat ≈ A₀
      wa = trans (wide-pair (wide-on σ)
             (wide-pair (trans (wide-up (cz 0)) (par refl target-CZ)) (wide-on σ))) (move n)

      wide-triangle : P₀ ▷ A₀ ▷ Y ▷ A₀ ▷ Y ≈ id
      wide-triangle = trans
        (sym (wide-pair (wide-on (cz 0)) (wide-pair wa (wide-pair wy (wide-pair wa wy)))))
        (trans (seq refl (seq (trans (par triangle refl) tensor-id) refl))
          (trans (seq refl left-unit) (lift² fb)))

      -- Conjugating the outer CZ by the inner CX leaves a phase
      -- on the two controls. The inner Z action cannot see those wires.
      pushed : Y ▷ A₀ ▷ Y ≈ A₀ ▷ P₀
      pushed = trans (sym left-unit) (trans (seq (sym leftInv) refl)
        (trans assoc (trans (seq refl (trans assoc wide-triangle)) right-unit)))
        where
          p² : P₀ ▷ P₀ ≈ id
          p² = trans (sym interchange) (trans (par (cz² 0) left-unit) tensor-id)
          leftInv : (A₀ ▷ P₀) ▷ (P₀ ▷ A₀) ≈ id
          leftInv = Theory.nested Euler (cz² (suc n)) p²

    module At (n : ℕ) where
      module H₀ = Conj (last (suc n)) (hh-all _)
      module K₀ = Conj (cx n) (square n)
      basis-up : (∀ a → last n ▷ compile n (X a) ▷ last n ≈ compile n (Z a)) →
                 ∀ a → H₀.wrap (up (compile n (X a))) ≈ up (compile n (Z a))
      basis-up basis a = trans push₃ (par refl (basis a))

      guard : ∀ a → cz n ∥ up (compile n (P a))
      guard a = H₀.send refl (trans push₃ (par refl (fix-all n a)))
                  (K₀.commute (Phase.scalar n a))

    diag₀ : ∀ a → cz 0 ∥ up (compile 0 (Z a))
    diag₀ a = H₀.send refl (basis-up (λ b → Had.twice (Code.short (Z b))) a)
               (K₀.commute (Two.With.axis A neg half π S Euler a))
      where open At 0

    module Step (n : ℕ) (ih : ∀ a → cz n ∥ up (compile n (Z a))) where
      open RouteTarget n
      module Swap = Conj (σ ⊗ id {suc n}) (swap² n)
      module Parity = Conj Y (lift² (square n))

      plain : ∀ a → A₀ ∥ up (up (compile n (Z a)))
      plain a = Swap.send (move n) (Swap.fixed (sym (D.disjoint σ (compile n (Z a)))))
                          (lift (ih a))

      parity : ∀ a → A₀ ∥ Parity.wrap (up (up (compile n (Z a))))
      parity a = Parity.shift (change pushed refl
        (sym (product (sym (plain a)) (D.disjoint (cz 0) (compile n (Z a))))))

      diagonal : ∀ a → A₀ ∥ up (compile (suc n) (Z a))
      diagonal a = change refl
        (trans (sym push) (seq refl (trans (sym push) (seq refl (sym push₃)))))
        (product (At.guard (suc n) (half a))
          (product (plain (half a)) (parity (neg (half a)))))

    diag : ∀ n a → cz n ∥ up (compile n (Z a))
    diag 0 = diag₀
    diag (suc n) = Step.diagonal n (diag n)

  -- Only the current width's basis change is needed for the return
  -- to the X axis, so the result can be used inside the width induction.
  axis : ∀ n → (∀ a → last n ▷ compile n (X a) ▷ last n ≈ compile n (Z a)) →
         ∀ a → read n (V (X a)) ≈ read n (U (X a))
  axis n basis a = K₀.fixed (H₀.send (H₀.twice (cx n))
    (trans (H₀.exchange (sym (basis-up basis a))) (H₀.twice _)) (diag n a))
    where open At n
