{-# OPTIONS --safe --cubical-compatible #-}

-- Two diagonal phases whose supports differ by just one wire.
-- Keep the two private wires at the front for induction, then use
-- naturality to return the second private wire to the last position.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Overlap (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Thesis A neg half π S using
  (module Theory ; σ ; right ; cross ; involution ; natural)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; guardZ ; pad)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Distance A neg half π S as Distance
import Circuit.Delorme.Guard A neg half π S as Guard
import Circuit.Delorme.Projection A neg half π as Projection
import Circuit.Delorme.Stage A neg half π S as Stage
import Circuit.Delorme.Commute A neg half π S as Commute
open import Circuit.Delorme.Target A neg half π S using (last)

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge Euler) where
  open Theory Euler using (module T ; wire ; slide-one ; swap² ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange ; tensor-id)
  open Guard.With Euler link using (_∥_ ; change ; product ; lift ; up ; push ;
                                    push₃ ; pad-cong ; pad-pair ; pad-top ; pad-up)
  module D = Distance.With Euler
  module St = Stage.With Euler
  module B = St.B
  module Project = Projection.Project Euler
  module Comm = Commute.With Euler link
  open Comm using (Plain ; Parity ; left)

  private
    swap : ∀ n → End (suc (suc n))
    swap n = σ ⊗ id {n}

    other : ∀ n → Angle → End (suc (suc n))
    other n a = swap n ▷ up (compile n (Z a)) ▷ swap n

  Paired : ℕ → Set
  Paired n = ∀ a b → other n a ∥ up (compile n (Z b))

  zero : Paired 0
  zero a b = change move refl (T.commute (compile 0 (Z a)) (compile 0 (Z b)))
    where
    strip = axiom (wire (right σ))
    move : other 0 a ≈ compile 0 (Z a) ⊗ id {1}
    move = trans (seq strip (seq refl strip)) (trans (seq refl (slide-one _))
      (trans (sym assoc) (trans (seq (axiom (wire involution)) refl) left-unit)))

  -- Both guard factors ignore the new target. Pad the previous
  -- commutation by one wire, including its front swaps.
  private
    extend : ∀ n → pad (suc n) (swap n) ≈ swap (suc n)
    extend 0 = pad-cong 1 (axiom (wire (right σ)))
    extend (suc n) = pad-top n

    guards : ∀ n → Paired n → ∀ a b →
      (swap (suc n) ▷ up (guardZ n a) ▷ swap (suc n)) ∥ up (guardZ n b)
    guards n prev a b = change (sym moved) (sym (pad-up n _))
      (trans (sym (pad-pair m _ _))
        (trans (pad-cong m (prev a b)) (pad-pair m _ _)))
      where
      m = suc n
      moved : pad m (other n a) ≈ swap m ▷ up (guardZ n a) ▷ swap m
      moved = trans (pad-pair m _ _)
        (seq (extend n) (trans (pad-pair m _ _) (seq (pad-up n _) (extend n))))

  step : (∀ a b → (a +θ b) ≈θ (b +θ a)) →
         ∀ n → St.Certified n → Plain n → Parity n → Paired n → Paired (suc n)
  step comm n cert plainₙ parity prev a b = change
    (trans (Swap.exchange (expand a)) (Swap.pair refl
      (Swap.pair (idle (half a)) (moved (neg (half a))))))
    (expand b) (factors (half a) (neg (half a)) (half b) (neg (half b)))
    where
    open Comm.At n using (module F ; module Swap)
    open Comm.At.Proof n comm cert plainₙ parity using
      (g ; u ; v ; gu ; vu ; expand ; fg ; fu-u ; fu-v) renaming (z to commuteZ)
    module Route = D.Proof link St.L.cx²

    idle : ∀ t → Swap.wrap (u t) ≈ u t
    idle t = Swap.fixed (D.disjoint σ _)

    moved : ∀ t → Swap.wrap (v t) ≈ F.wrap (u t)
    moved t = Swap.pair swap-cx (Swap.pair (idle t) swap-cx)
      where swap-cx = sym (Route.by-control n)

    -- The first phase has one private control. Hence it uses a
    -- different CX (F) from the second phase's CX (inside v).
    far : ∀ t r → F.wrap (u t) ∥ g r
    far t r = change refl (sym (fg r)) (F.preserve (sym (gu r t)))

    factors : ∀ t r p q →
      (Swap.wrap (g t) ▷ u t ▷ F.wrap (u r)) ∥ (g p ▷ u p ▷ v q)
    factors t r p q =
      left (product (guards n prev t p)
        (product (change refl (sym (idle p)) (Swap.preserve (gu t p)))
                 (Swap.reflect (change (Swap.twice _) (moved q) (sym (far q t))))))
      (left (product (sym (gu p t))
        (product (lift (lift (commuteZ t p))) (sym (vu q t))))
            (product (far r p) (product (fu-u r p) (fu-v r q))))

  -- In the original order, a phase on the first n+1 wires and a
  -- phase on the last n+1 wires overlap in the middle n wires.
  private
    -- Transport a commutation along a right-invertible route.
    through : ∀ {i} {g h u f r : End i} → f ▷ r ≈ id →
              g ▷ f ≈ f ▷ h → u ∥ f → h ∥ u → g ∥ u
    through {g = g} {h} {u} {f} fr move fixed e =
      trans (sym right-unit) (trans (seq refl (sym fr))
        (trans (sym assoc) (trans (seq (trans first (trans (seq refl e) (sym second))) refl)
          (trans assoc (trans (seq refl fr) right-unit)))))
      where
      first : (g ▷ u) ▷ f ≈ f ▷ h ▷ u
      first = trans assoc (trans (seq refl fixed)
        (trans (sym assoc) (trans (seq move refl) assoc)))
      second : (u ▷ g) ▷ f ≈ f ▷ u ▷ h
      second = trans assoc (trans (seq refl move)
        (trans (sym assoc) (trans (seq fixed refl) assoc)))

    -- The longer crossing ends with the swap of the two private
    -- wires, which cancels the last swap in the definition of other.
    slide : ∀ n a → guardZ n a ▷ up (cross n) ≈ up (cross n) ▷ other n a
    slide n a = trans (sym right-unit) (trans (seq refl (sym square))
      (trans (sym assoc) (trans (seq (trans assoc (axiom (wire (natural (compile n (Z a)))))) refl)
        (trans assoc assoc))))
      where
      square : swap n ▷ swap n ≈ id
      square = trans (sym interchange)
        (trans (par (axiom (wire involution)) left-unit) tensor-id)

    split : Project.Facts → ∀ t → P t B.≈ (X π • Z t • X π) • Z t
    split facts t = B.sym (B.trans (B.cong (flip t) B.refl)
      (B.trans B.assoc (B.trans (B.cong B.refl cancel) B.right-unit)))
      where
      open Project.Facts facts
      cancel : Z (neg t) • Z t B.≈ ε
      cancel = B.trans (B.axiom (B.z+ (neg t) t))
        (B.trans (B.axiom (B.zθ (Monoid.trans A (comm (neg t) t) (inverseʳ t))))
                 (B.axiom B.z₀))

  -- Basis change supplies X, the scalar/flip relation supplies P,
  -- and finally the defining half-angle equation supplies R.
  plain : Project.Facts → ∀ n → St.Certified n → Paired n →
          (∀ a → compile n (Z a) ∥ cross n) → Plain n
  plain facts n cert paired cyclic a w = sym (word w)
    where
    module H = Comm.Conj (last (suc n)) (St.L.hh-all (suc n))
    open St.Certified cert using (derive ; basis)

    Pass : W → Set
    Pass u = guardZ n a ∥ up (compile n u)

    join : ∀ {u v} → Pass u → Pass v → Pass (u • v)
    join {u} {v} p q = change refl (trans (par refl (St.D.equal (Code.seq n u v))) (sym push))
                               (product p q)

    diagonal : ∀ t → Pass (Z t)
    diagonal t = through (lift² (D.go-back n)) (slide n a) (lift (cyclic t)) (paired a t)

    rotated : ∀ t → Pass (X t)
    rotated t = H.reflect (change (St.L.fix-all (suc n) a)
                            (trans push₃ (par refl (basis t))) (diagonal t))

    scalar : ∀ t → Pass (P t)
    scalar t = change refl (par refl (derive (split facts t)))
      (join (join (rotated π) (join (diagonal t) (rotated π))) (diagonal t))

    word : ∀ u → Pass u
    word ε = change refl (trans (par refl (St.D.equal (Code.unit n))) tensor-id)
                     (trans right-unit (sym left-unit))
    word [ phase t ]ʷ = scalar t
    word [ z t ]ʷ = diagonal t
    word [ x t ]ʷ = rotated t
    word [ rx t ]ʷ = change refl (par refl (derive (B.axiom (B.expand t))))
                          (join (scalar (neg (half t))) (rotated t))
    word (u • v) = join (word u) (word v)
