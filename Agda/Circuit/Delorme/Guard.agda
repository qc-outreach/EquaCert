{-# OPTIONS --safe --cubical-compatible #-}

-- A CX from the first to the last wire preserves the phase on the
-- control bank. The proof uses circuit derivations throughout.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Guard (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm ; +-assoc ; ≡-irrelevant)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Circuit.Delorme.Language A neg half π using (Angle ; W ; Z ; _•_)
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
open import Circuit.Delorme.Thesis A neg half π S using
  (module Theory ; σ ; CX ; cross ; left ; right ; regroup)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx ; guardZ ; pad)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Distance A neg half π S as Distance
import Circuit.Delorme.Scalar A neg half π S as Scalar
import Circuit.Delorme.Local A neg half π S as Local
import Circuit.Delorme.Derivation A neg half π S as Derivation

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge Euler) where
  open Theory Euler using (module T ; module Prior ; wire ; nested ; swap² ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange ; tensor-id)
  open Local.With Euler using (cx² ; cx-pass)
  open Derivation.At using (read)
  open Scalar.With Euler link using (middle)
  module D = Distance.With Euler
  module Route = D.Proof link cx²

  module Helpers where
    variable
      i j k n : ℕ
      f g r t v : End n

    up : End n → End (suc n)
    up f = id {1} ⊗ f

    push : up f ▷ up g ≈ up (f ▷ g)
    push = trans (sym interchange) (par left-unit refl)

    push₃ : up f ▷ up g ▷ up r ≈ up (f ▷ g ▷ r)
    push₃ = trans (seq refl push) push

    infix 4 _∥_
    _∥_ : End n → End n → Set
    f ∥ g = f ▷ g ≈ g ▷ f

    change : f ≈ r → g ≈ t → r ∥ t → f ∥ g
    change p q e = trans (seq p q) (trans e (seq (sym q) (sym p)))

    product : f ∥ g → f ∥ r → f ∥ (g ▷ r)
    product p q = trans (sym assoc) (trans (seq p refl)
                  (trans assoc (trans (seq refl q) (sym assoc))))

    lift : f ∥ g → up f ∥ up g
    lift e = trans push (trans (par refl e) (sym push))

    -- Cast the widths, never the underlying gate labels. In particular
    -- padding on the right distributes over composition and over up.
    cast = E.subst End

    respect : ∀ (q : i ≡ j) {a b : End i} → a ≈ b → cast q a ≈ cast q b
    respect E.refl e = e

    pull : ∀ (q : i ≡ j) (p : k + i ≡ k + j) (a : End k) (b : End i) →
           cast p (a ⊗ b) ≈ a ⊗ cast q b
    pull E.refl p a b rewrite ≡-irrelevant p E.refl = refl

    cast-pass : ∀ (q : i ≡ j) {a b : End i} → a ∥ b → cast q a ∥ cast q b
    cast-pass E.refl e = e

    pad-cong : ∀ n {a b} → a ≈ b → pad n a ≈ pad n b
    pad-cong n e = respect (+-comm (suc n) 1) (par e refl)

    pad-pair : ∀ n (a b : End (suc n)) → pad n (a ▷ b) ≈ pad n a ▷ pad n b
    pad-pair n a b = point (+-comm (suc n) 1)
      where
      point : ∀ {j} (q : suc n + 1 ≡ j) → cast q ((a ▷ b) ⊗ id {1}) ≈
              cast q (a ⊗ id {1}) ▷ cast q (b ⊗ id {1})
      point E.refl = trans (par refl (sym left-unit)) interchange

    pad-up : ∀ n a → pad (suc n) (up a) ≈ up (pad n a)
    pad-up n a = trans (respect (+-comm (suc (suc n)) 1)
                          (axiom (wire (regroup (id {1}) a (id {1})))))
                       (pull (+-comm (suc n) 1) _ (id {1}) _)

    top : ∀ n → End (suc (suc (suc n)))
    top n = σ ⊗ id {suc n}

    pad-top : ∀ n → pad (suc (suc n)) (top n) ≈ top (suc n)
    pad-top n = trans (respect (+-comm (suc (suc (suc n))) 1)
                          (axiom (wire (regroup σ (id {suc n}) (id {1})))))
      (trans (pull (+-comm (suc n) 1) _ σ _) (par refl idle))
      where
      idle : cast (+-comm (suc n) 1) (id {suc n} ⊗ id {1}) ≈ id
      idle = point (+-comm (suc n) 1)
        where
        point : ∀ {j} (q : suc n + 1 ≡ j) → cast q (id {suc n} ⊗ id {1}) ≈ id
        point E.refl = tensor-id

    -- The swap on the last pair can be built recursively or as a
    -- single operation after m idle wires.
    end-swap : ∀ m → End (suc (suc m))
    end-swap 0 = σ
    end-swap (suc m) = up (end-swap m)

    as-block : ∀ m → end-swap m ≈ cast (+-comm m 2) (id {m} ⊗ σ)
    as-block 0 = sym (axiom (wire (left σ)))
    as-block (suc m) = trans (par refl (as-block m))
      (sym (trans (respect (+-comm (suc m) 2)
                    (trans (par (sym tensor-id) refl)
                           (axiom (wire (regroup (id {1}) (id {m}) σ)))))
                  (pull (+-comm m 2) _ (id {1}) _)))

    -- Double padding leaves the two swapped wires disjoint.
    double : ∀ n a → pad (suc n) (pad n a) ≈
                      cast (+-comm (suc n) 2) (a ⊗ id {2})
    double n a = point (+-comm (suc n) 1) (+-comm (suc (suc n)) 1) (+-comm (suc n) 2)
      where
      uncast : ∀ {i j} (q : i ≡ j) {f : End i} {g : End j} → cast q f ≈ g → f ≈ cast (E.sym q) g
      uncast E.refl e = e

      point : ∀ {i j} (p : suc n + 1 ≡ i) (q : i + 1 ≡ j) (r : suc n + 2 ≡ j) →
              cast q (cast p (a ⊗ id {1}) ⊗ id {1}) ≈ cast r (a ⊗ id {2})
      point E.refl E.refl r rewrite ≡-irrelevant r (E.sym (+-assoc (suc n) 1 1)) =
        uncast (+-assoc (suc n) 1 1) (trans (axiom (wire (regroup a (id {1}) (id {1}))))
                                             (par refl tensor-id))

    disjoint : ∀ n a → end-swap (suc n) ∥ pad (suc n) (pad n a)
    disjoint n a = change (as-block (suc n)) (double n a)
      (cast-pass (+-comm (suc n) 2) (sym (T.commute a σ)))

    module Front (n : ℕ) where
      open Prior.Around (top n) (swap² n) public

      preserve : ∀ {a b} → a ∥ b → wrap a ∥ wrap b
      preserve e = trans (sym (pair refl refl)) (trans (exchange e) (pair refl refl))

      untouched : ∀ (a : End (suc n)) → wrap (up (up a)) ≈ up (up a)
      untouched a = trans (seq refl (D.disjoint σ a)) (remove _)

    -- The same first-wire crossing works when an extra idle wire
    -- follows the two endpoints.
    near-step : ∀ n → pad (suc (suc n)) (cx (suc n)) ≈
                       Front.wrap (suc n) (up (pad (suc n) (cx n)))
    near-step n = trans (pad-cong m (Route.by-control n))
      (trans (pad-pair m _ _)
        (seq (pad-top n) (trans (pad-pair m _ _) (seq (pad-up (suc n) _) (pad-top n)))))
      where m = suc (suc n)

    -- Moving the target one wire to the right amounts to conjugating
    -- by the final swap. Only the base case needs the target route.
    shift : ∀ n → cx (suc n) ≈ end-swap (suc n) ▷ pad (suc n) (cx n) ▷ end-swap (suc n)
    shift 0 = trans (Route.by-target 1) (seq (par refl go) (seq refl (par refl back)))
      where
      go : cross 1 ≈ σ
      go = trans (seq tensor-id (axiom (wire (right σ)))) left-unit
      back : Distance.return-wire 1 ≈ σ
      back = trans (seq (axiom (wire (right σ))) tensor-id) right-unit
    shift (suc n) = trans (Route.by-control (suc n))
      (trans (F.exchange (trans (par refl (shift n)) (sym push₃)))
             (F.pair same (F.pair (sym (near-step n)) same)))
      where
      module F = Front (suc n)
      same = F.untouched (end-swap n)

    -- The three-wire CX 1→3 is (A B)² for A = CX 1→2, B = CX 2→3.
    -- A (A B)² reduces to B A B, an involution. Hence A commutes with
    -- the distant CX, itself an involution by the routing theorem.
    adjacent : cx 1 ∥ pad 1 (cx 0)
    adjacent = trans (sym right-unit) (trans (seq refl (sym square))
      (trans (sym assoc) (trans (seq (nested (Route.distant 0) aa) refl) left-unit)))
      where
      a = CX ⊗ id {1}
      b = up CX
      aa : a ▷ a ≈ id
      aa = trans (sym interchange) (trans (par cx² left-unit) tensor-id)
      bb = lift² cx²
      module B = Prior.Around b bb
      simplify : a ▷ cx 1 ≈ B.wrap a
      simplify = trans (seq refl assoc)
        (trans (sym assoc) (trans (seq aa refl) (trans left-unit assoc)))
      square : (a ▷ cx 1) ▷ (a ▷ cx 1) ≈ id
      square = trans (seq simplify simplify)
        (trans (sym (B.pair refl refl)) (trans (B.exchange aa)
          (trans (seq refl left-unit) bb)))

  open Helpers public using (_∥_ ; change ; product ; lift ; up ; push ; push₃ ;
    cast ; respect ; cast-pass ; pad-cong ; pad-pair ; pad-up ; pad-top ; top ;
    double ; end-swap ; as-block ; shift ; disjoint ; near-step ; module Front)
  open Helpers using (adjacent)

  -- CX gates with the same control and adjacent final targets commute.
  shared-control : ∀ n → cx (suc n) ▷ pad (suc n) (cx n) ≈ pad (suc n) (cx n) ▷ cx (suc n)
  shared-control 0 = adjacent
  shared-control (suc n) = change (Route.by-control (suc n)) (near-step n)
    (Front.preserve (suc n) (lift (shared-control n)))

  private
    -- Moving the target away from an already idle wire preserves a
    -- commutation. The final swap has two idle wires to work with.
    carry : ∀ n a → cx n ∥ pad n a →
      cx (suc n) ∥ pad (suc n) (pad n a)
    carry n a e = change (shift n) refl (sym (product swap (product step swap)))
      where
      swap = sym (disjoint n a)
      step : pad (suc n) (pad n a) ∥ pad (suc n) (cx n)
      step = trans (sym (pad-pair (suc n) _ _))
        (trans (pad-cong (suc n) (sym e)) (pad-pair (suc n) _ _))

  -- In the expansion G(a/2) U(Z(a/2)) V(Z(−a/2)) of the smaller Z,
  -- the first factor uses induction. U is on the intervening wires.
  -- Each of the two parity gates shares the first control with CX.
  cx-guard : ∀ n a → cx n ▷ guardZ n a ≈ guardZ n a ▷ cx n
  cx-guard 0 a = cx-pass a
  cx-guard (suc n) a =
    chain (carry n (compile n (Z t)) (cx-guard n t))
      (chain (inside t)
        (chain (shared-control n)
          (chain (inside (neg t)) (shared-control n))))
    where
    t = half a
    chain : ∀ {g h : End (suc (suc n))} →
            cx (suc n) ∥ pad (suc n) g → cx (suc n) ∥ pad (suc n) h →
            cx (suc n) ∥ pad (suc n) (g ▷ h)
    chain p q = change refl (pad-pair (suc n) _ _) (product p q)
    inside : ∀ b → cx (suc n) ∥ pad (suc n) (up (compile n (Z b)))
    inside b = change refl (pad-up n (compile n (Z b))) (middle n (compile n (Z b)))

  parity-pass : ∀ n a b → read n (U b • G a) ≈ read n (G a • U b) →
                          read n (V b • G a) ≈ read n (G a • V b)
  parity-pass n a b plain = sym (product through (product (sym plain) through))
    where through = sym (cx-guard n a)
