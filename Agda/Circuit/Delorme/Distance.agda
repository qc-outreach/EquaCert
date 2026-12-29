{-# OPTIONS --safe --cubical-compatible #-}

-- Reduce arbitrary-distance CX routing to a single three-wire equation.
-- All steps are derivations over QC, independent of matrix semantics.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Distance (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (ℕ ; suc)
open import Circuit.Delorme.Language A neg half π using (Angle)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; cx ; ladder)
open C using (id ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
open import Circuit.Delorme.Placement A neg half π S using (front ; back ; Hguard ; reverse-CX)

private
  up : ∀ {n} → End n → End (suc n)
  up f = id {1} ⊗ f

  -- A padded gate on the first two wires.
  head : ∀ n → End 2 → End (suc (suc n))
  head n f = f ⊗ id {n}

return-wire : ∀ n → End (suc n)
return-wire 0 = id
return-wire (suc n) = head n σ ▷ up (return-wire n)

private
  tail : ∀ n → End (suc n)
  tail 0 = id
  tail (suc n) = ladder n

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler using (module T ; ax ; wire ; hh ; fb ; bf ; swap² ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ;
                right-unit ; interchange ; tensor-id)

  Bridge : Set
  Bridge = head 1 CX ▷ up CX ▷ head 1 CX ▷ up CX ≈ head 1 σ ▷ up CX ▷ head 1 σ

  private
    variable
      n : ℕ
      f g h′ k : End n

    pair : f ▷ g ≈ h′ → f ▷ g ▷ k ≈ h′ ▷ k
    pair eq = trans (sym assoc) (seq eq refl)

    erase : f ▷ f ≈ id → f ▷ f ▷ g ≈ g
    erase eq = trans (pair eq) left-unit

    push : up f ▷ up g ≈ up (f ▷ g)
    push = trans (sym interchange) (par left-unit refl)

    push₃ : up f ▷ up g ▷ up h′ ≈ up (f ▷ g ▷ h′)
    push₃ = trans (seq refl push) push

    pad² : ∀ m {a : End 2} → a ▷ a ≈ id → head m a ▷ head m a ≈ id
    pad² m p = trans (sym interchange) (trans (par p left-unit) tensor-id)

    -- f and b need only cancel in this order to preserve products.
    module Around {m : ℕ} (f b : End m) (bf : b ▷ f ≈ id) where
      wrap : End m → End m
      wrap v = f ▷ v ▷ b

      congruent : ∀ {v w} → v ≈ w → wrap v ≈ wrap w
      congruent e = seq refl (seq e refl)

      product : ∀ {v w} → wrap v ▷ wrap w ≈ wrap (v ▷ w)
      product = trans assoc (seq refl (trans assoc (trans
        (seq refl (trans (pair bf) left-unit)) (sym assoc))))

      fixed : ∀ {v} → f ▷ b ≈ id → f ▷ v ≈ v ▷ f → wrap v ≈ v
      fixed fb commute = trans (pair commute)
        (trans assoc (trans (seq refl fb) right-unit))

      square : ∀ {v} → f ▷ b ≈ id → v ▷ v ≈ id → wrap v ▷ wrap v ≈ id
      square fb vv = trans product (trans (congruent vv)
                       (trans (seq refl left-unit) fb))

    -- Swap the first two controls or the final two targets. Naturality
    -- identifies the two routes to a first-to-last CX on three wires.
    adjacent : head 1 σ ▷ up CX ▷ head 1 σ ≈ up σ ▷ head 1 CX ▷ up σ
    adjacent = trans (sym left-unit) (trans (seq (sym inv) refl)
      (trans assoc (seq refl (trans (sym assoc) (trans (pair (sym slide))
        (trans assoc (seq refl remove)))))))
      where
        inv = lift² (axiom (wire involution))

        one : cross 1 ≈ σ
        one = trans (seq tensor-id (axiom (wire (right σ)))) left-unit

        two : cross 2 ≈ up σ ▷ head 1 σ
        two = seq (par refl one) refl

        slide : head 1 CX ▷ (up σ ▷ head 1 σ) ≈ (up σ ▷ head 1 σ) ▷ up CX
        slide = trans (seq refl (sym two)) (trans (axiom (wire (natural CX))) (seq two refl))

        remove : (up σ ▷ head 1 σ) ▷ head 1 σ ≈ up σ
        remove = trans assoc (trans (seq refl (swap² 0)) right-unit)

    extend : ∀ m {a b : End 3} {u v : End (suc (suc (suc m)))} →
             u ≈ a ⊗ id {m} → v ≈ b ⊗ id {m} → u ▷ v ≈ (a ▷ b) ⊗ id {m}
    extend m p q = trans (seq p q) (trans (sym interchange) (par refl left-unit))

    head₃ : ∀ m a → head (suc m) a ≈ head 1 a ⊗ id {m}
    head₃ m a = sym (trans (axiom (wire (regroup a (id {1}) (id {m})))) (par refl tensor-id))

    up₃ : ∀ m a → up (head m a) ≈ up a ⊗ id {m}
    up₃ m a = sym (axiom (wire (regroup (id {1}) a (id {m}))))

    other-route : ∀ m → head (suc m) σ ▷ up (head m CX) ▷ head (suc m) σ ≈
                           up (head m σ) ▷ head (suc m) CX ▷ up (head m σ)
    other-route m =
      trans (extend m (head₃ m σ) (extend m (up₃ m CX) (head₃ m σ)))
      (trans (par adjacent refl)
        (sym (extend m (up₃ m σ) (extend m (head₃ m CX) (up₃ m σ)))))

  disjoint : ∀ {m} (a : End 2) (u : End m) →
             up (up u) ▷ head m a ≈ head m a ▷ up (up u)
  disjoint {m} a u = trans (seq grouped refl)
    (trans (sym (T.commute a u)) (seq refl (sym grouped)))
    where
      grouped : up (up u) ≈ id {2} ⊗ u
      grouped = trans (sym (axiom (wire (regroup (id {1}) (id {1}) u)))) (par tensor-id refl)

  go-back : ∀ m → cross m ▷ return-wire m ≈ id
  go-back 0 = left-unit
  go-back (suc m) = Theory.nested Euler (lift² (go-back m))
                                       (pad² m (axiom (wire involution)))

  back-go : ∀ m → return-wire m ▷ cross m ≈ id
  back-go 0 = left-unit
  back-go (suc m) = Theory.nested Euler (pad² m (axiom (wire involution)))
                                       (lift² (back-go m))

  private
    -- The ladder itself is an involution by construction. The suffix in
    -- cx is shifted one wire farther right and acts on neither leading bit.
    unwrap : ∀ m → ladder m ▷ up (tail m) ≈ cx m
    unwrap 0 = trans (seq refl tensor-id) right-unit
    unwrap (suc m) = refl

    -- If a▷b = c and b is involutive, then c▷b = a.
    undo : f ▷ g ≈ h′ → g ▷ g ≈ id → h′ ▷ g ≈ f
    undo eq sq = trans (seq (sym eq) refl)
      (trans assoc (trans (seq refl sq) right-unit))

    -- Unconditional recursion on the ladder length would leave an extra
    -- parity suffix. Cancel it around the first CX by disjointness.
    reduce : ∀ {m} (a r q t : End m) →
             r ▷ t ≈ q → r ▷ r ≈ id → q ▷ q ≈ id → t ▷ t ≈ id → t ▷ a ≈ a ▷ t →
             (a ▷ r ▷ a) ▷ r ≈ a ▷ q ▷ a ▷ q
    reduce a r q t rt rr qq tt ta = trans assoc (seq refl (trans assoc
      (trans (seq (sym (undo rt tt)) (seq refl (sym (undo rq qq))))
      (trans assoc (seq refl (trans (pair ta) (trans assoc (seq refl (erase tt)))))))))
      where
        rq : r ▷ q ≈ t
        rq = trans (seq refl (sym rt)) (erase rr)

  -- The adjacent-pair identity reduces to two cancellations of H.
  local-cz : Hguard 0 ▷ reverse-CX 0 ▷ Hguard 0 ≈ cz 0
  local-cz = trans (seq refl (trans assoc (seq refl assoc)))
    (trans (sym assoc) (seq first (seq refl second)))
    where
      first : Hguard 0 ▷ H ⊗ H ≈ last 1
      first = trans (sym interchange) (par (axiom (ax hh)) left-unit)
      second : H ⊗ H ▷ Hguard 0 ≈ last 1
      second = trans (sym interchange) (par (axiom (ax hh)) right-unit)

  module Proof (link : Bridge) (local² : CX ▷ CX ≈ id) where
    private
      ladder² : ∀ m → ladder m ▷ ladder m ≈ id
      ladder² 0 = local²
      ladder² (suc m) = Around.square (head (suc m) CX) (head (suc m) CX)
        (pad² _ local²) (pad² _ local²) (lift² (ladder² m))

      tail² : ∀ m → tail m ▷ tail m ≈ id
      tail² 0 = left-unit
      tail² (suc m) = ladder² m

      route : ∀ m → End (suc (suc m))
      route m = up (cross m) ▷ head m CX ▷ up (return-wire m)

      square : ∀ m → cx m ≈ route m → cx m ▷ cx m ≈ id
      square m eq = trans (seq eq eq)
        (Around.square (up (cross m)) (up (return-wire m))
          (lift² (back-go m)) (lift² (go-back m)) (pad² _ local²))

      padded : ∀ m →
        head (suc m) CX ▷ up (head m CX) ▷ head (suc m) CX ▷ up (head m CX)
        ≈ head (suc m) σ ▷ up (head m CX) ▷ head (suc m) σ
      padded m =
        trans (extend m a (extend m b (extend m a b)))
          (trans (par link refl) (sym (extend m s (extend m b s))))
        where
          a = head₃ m CX
          b = up₃ m CX
          s = head₃ m σ

      -- Pull the target to wire three, use the three-wire identity,
      -- then return the target. Neither leading wire is touched by the trip.
      module Stage (m : ℕ) (ih : cx m ≈ route m) where
        F = up (up (cross m))
        B = up (up (return-wire m))
        module W = Around F B (lift² (lift² (back-go m)))
        a = head (suc m) CX
        s = head (suc m) σ
        b = up (head m CX)
        q = up (cx m)

        on-head : ∀ u → W.wrap (head (suc m) u) ≈ head (suc m) u
        on-head u = W.fixed (lift² (lift² (go-back m))) (disjoint u (cross m))

        on-tail : W.wrap b ≈ q
        on-tail = trans push₃ (par refl (sym ih))

        pairwise : ∀ {i j r v} → W.wrap i ≈ r → W.wrap j ≈ v → W.wrap (i ▷ j) ≈ r ▷ v
        pairwise p e = trans (sym W.product) (seq p e)

        near : W.wrap (a ▷ b ▷ a ▷ b) ≈ a ▷ q ▷ a ▷ q
        near = pairwise (on-head CX) (pairwise on-tail (pairwise (on-head CX) on-tail))

        moved : W.wrap (s ▷ b ▷ s) ≈ s ▷ q ▷ s
        moved = pairwise (on-head σ) (pairwise on-tail (on-head σ))

        cleared : cx (suc m) ≈ a ▷ q ▷ a ▷ q
        cleared = reduce a (up (ladder m)) q (up (up (tail m)))
          (trans push (par refl (unwrap m))) (lift² (ladder² m))
          (lift² (square m ih)) (lift² (lift² (tail² m))) (disjoint CX (tail m))

        step : cx (suc m) ≈ s ▷ q ▷ s
        step = trans cleared (trans (sym near) (trans (W.congruent (padded m)) moved))

        advance : cx (suc m) ≈ route (suc m)
        advance = trans cleared (trans (sym near)
          (trans (W.congruent (trans (padded m) (other-route m)))
          (trans (seq refl (trans assoc (seq refl (trans assoc (seq refl push)))))
            (trans (sym assoc) (seq push refl)))))

    by-target : ∀ m → cx m ≈ up (cross m) ▷ head m CX ▷ up (return-wire m)
    by-target 0 = sym (trans (seq tensor-id (seq (axiom (wire (right CX))) tensor-id))
                           (trans left-unit right-unit))
    by-target (suc m) = Stage.advance m (by-target m)

    distant : ∀ m → cx (suc m) ▷ cx (suc m) ≈ id
    distant m = square (suc m) (by-target (suc m))

    -- A first-to-last CX also factors through the second wire.
    triangle : ∀ m → cx (suc m) ≈ head (suc m) CX ▷ up (cx m) ▷ head (suc m) CX ▷ up (cx m)
    triangle m = Stage.cleared m (by-target m)

    by-control : ∀ m → cx (suc m) ≈ head (suc m) σ ▷ up (cx m) ▷ head (suc m) σ
    by-control m = Stage.step m (by-target m)

    private
      -- Only the first two wires move at this stage. H on the last
      -- wire therefore passes through the swap by interchange.
      move-cz : ∀ m → head (suc m) σ ▷ up (cz m) ▷ head (suc m) σ ≈ cz (suc m)
      move-cz m = trans (D.congruent (sym push₃))
        (trans (sym D.product)
          (seq unchanged (trans (sym D.product) (seq (sym (by-control m)) unchanged))))
        where
          module D = Around (head (suc m) σ) (head (suc m) σ) (swap² m)
          unchanged : D.wrap (up (last (suc m))) ≈ last (suc (suc m))
          unchanged = D.fixed (swap² m) (sym (disjoint σ (last m)))

      strip : ∀ m (u : End (suc (suc m))) →
              front (suc m) ▷ (head (suc m) σ ▷ up u ▷ head (suc m) σ) ▷ back (suc m)
                ≈ up (front m ▷ u ▷ back m)
      strip m u = trans assoc (trans (seq refl
          (trans (seq refl assoc) (trans (erase (swap² m))
             (trans assoc (seq refl (erase (swap² m))))))) push₃)

    -- First-to-last CX and CZ routed back to an adjacent pair.
    bottom : ∀ m → End (suc (suc m))
    bottom 0 = CX
    bottom (suc m) = up (bottom m)

    placed : ∀ m → front m ▷ cx m ▷ back m ≈ bottom m
    placed 0 = trans left-unit right-unit
    placed (suc m) = trans (seq refl (seq (by-control m) refl))
      (trans (strip m (cx m)) (par refl (placed m)))

    orient : ∀ m → Hguard m ▷ reverse-CX m ▷ Hguard m ≈ front m ▷ cz m ▷ back m
    orient 0 = trans local-cz (sym (trans left-unit right-unit))
    orient (suc m) = trans push₃ (trans (par refl (orient m))
      (trans (sym (strip m (cz m))) (seq refl (seq (move-cz m) refl))))
