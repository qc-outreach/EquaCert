{-# OPTIONS --safe --cubical-compatible #-}

-- An unconditional Z on the last wire commutes with the common-control
-- diagonal and its parity conjugate, at every width.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Plain (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (ℕ ; suc)
open import Circuit.Delorme.Language A neg half π using (Angle ; Z ; P)
open import Circuit.Delorme.Step A neg half π using (U ; V)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx ; short ; pad)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Derivation as Derivation
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Scalar as Scalar
import Circuit.Delorme.Local as Local
import Circuit.Delorme.Two as Two

private
  up : ∀ {n} → End n → End (suc n)
  up f = id {1} ⊗ f

target : ∀ n → End 1 → End (suc n)
target 0 g = g
target (suc n) g = up (target n g)

plain : ∀ n → Angle → End (suc n)
plain n a = target n (short (Z a))

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge A neg half π S Euler) where
  open Theory Euler using (module T ; module Prior ; ax ; wire ; slide-padded ; lift² ; swap²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange ; tensor-id)
  open Derivation.At A neg half π S using (read)
  open Local.With A neg half π S Euler using (cx²)
  module D = Distance.With A neg half π S Euler
  module Route = D.Proof link cx²
  module Phase = Scalar.With A neg half π S Euler link

  private
    variable
      n : ℕ
      f g r t : End n

    infix 4 _∥_
    _∥_ : End n → End n → Set
    f ∥ g = f ▷ g ≈ g ▷ f

    change : g ≈ t → f ∥ t → f ∥ g
    change p e = trans (seq refl p) (trans e (seq (sym p) refl))

    product : f ∥ g → f ∥ r → f ∥ (g ▷ r)
    product p q = trans (sym assoc) (trans (seq p refl)
                  (trans assoc (trans (seq refl q) (sym assoc))))

    push : up f ▷ up g ≈ up (f ▷ g)
    push = trans (sym interchange) (par left-unit refl)

    push₃ : up f ▷ up g ▷ up r ≈ up (f ▷ g ▷ r)
    push₃ = trans (seq refl push) push

    lift : f ∥ g → up f ∥ up g
    lift p = trans push (trans (par refl p) (sym push))

    module Place (F B : End n) (fb : F ▷ B ≈ id) (bf : B ▷ F ≈ id) where
      route : End n → End n
      route u = F ▷ u ▷ B

      give : ∀ {i u} → u ▷ F ≈ F ▷ i → route i ≈ u
      give e = trans (sym assoc) (trans (seq (sym e) refl)
                 (trans assoc (trans (seq refl fb) right-unit)))

      pair : ∀ {u v i j} → route u ≈ i → route v ≈ j → route (u ▷ v) ≈ i ▷ j
      pair {u} {v} p q = trans (sym merged) (seq p q)
        where
          merged : route u ▷ route v ≈ route (u ▷ v)
          merged = trans assoc (seq refl (trans assoc (trans
            (seq refl (trans (sym assoc) (trans (seq bf refl) left-unit))) (sym assoc))))

      send : ∀ {u v i j} → route u ≈ i → route v ≈ j → u ∥ v → i ∥ j
      send p q e = trans (sym (pair p q)) (trans (seq refl (seq e refl)) (pair q p))

    slide : ∀ n g → target n g ▷ cross n ≈ cross n ▷ g ⊗ id {n}
    slide 0 g = trans right-unit (sym (trans left-unit (axiom (wire (right g)))))
    slide (suc n) g = trans (sym assoc) (trans (seq step refl)
      (trans assoc (trans (seq refl (slide-padded n g)) (sym assoc))))
      where
        step : up (target n g) ▷ up (cross n) ≈ up (cross n) ▷ up (g ⊗ id {n})
        step = trans (sym interchange) (trans (par refl (slide n g)) interchange)

  last-pad : ∀ n a (g : End (suc n)) → plain (suc n) a ∥ pad n g
  last-pad n a g = R.send (R.give (slide (suc n) (short (Z a))))
    (R.give (axiom (wire (natural g)))) (T.commute (short (Z a)) g)
    where module R = Place (cross (suc n)) (Distance.return-wire A neg half π S (suc n))
                         (D.go-back _) (D.back-go _)

  -- Route the two-wire CZ equation to the first and last wires.
  private
    had : ∀ n → target n H ≈ last n
    had 0 = refl
    had (suc n) = par refl (had n)

    module RoutePair (n : ℕ) where
      F = up (cross n)
      B = up (Distance.return-wire A neg half π S n)
      module R = Place F B (lift² (D.go-back n)) (lift² (D.back-go n))

      carry : End 2 → End (suc (suc n))
      carry u = R.route (u ⊗ id {n})

      pair : ∀ {u v i j} → carry u ≈ i → carry v ≈ j → carry (u ▷ v) ≈ i ▷ j
      pair p q = trans (seq refl (seq (trans (par refl (sym left-unit)) interchange) refl))
                       (R.pair p q)

      front : ∀ f → carry (f ⊗ id {1}) ≈ f ⊗ id {suc n}
      front f = trans (seq refl (seq
        (trans (axiom (wire (regroup f (id {1}) (id {n})))) (par refl tensor-id)) refl))
        (R.give (T.commute f (cross n)))

      rear : ∀ f → carry (up f) ≈ target (suc n) f
      rear f = trans (seq refl (seq (axiom (wire (regroup (id {1}) f (id {n})))) refl))
               (R.give (trans push (trans (par refl (slide n f)) (sym push))))

      hc : carry (up H) ≈ last (suc n)
      hc = trans (rear H) (had (suc n))

      cc : carry CX ≈ cx n
      cc = sym (Route.by-target n)

      raised : carry (cz 0) ≈ cz n
      raised = pair hc (pair cc hc)

  cz-phase : ∀ n → cz n ≈ short (Z (half π)) ⊗ id {suc n} ▷ plain (suc n) (half π) ▷
                           cx n ▷ plain (suc n) (neg (half π)) ▷ cx n
  cz-phase n = trans (sym raised) (trans (seq refl (seq (par expanded refl) refl))
          (pair (front z) (pair (rear z) (pair cc (pair (rear t₀) cc)))))
    where
      open RoutePair n
      z = short (Z (half π))
      t₀ = short (Z (neg (half π)))
      expanded : cz 0 ≈ z ⊗ id {1} ▷ up z ▷ CX ▷ up t₀ ▷ CX
      expanded = trans (axiom (ax Theory.cz))
        (trans (seq (trans (par (sym right-unit) (sym left-unit)) interchange) refl) assoc)

  private
    square : ∀ n → cx n ▷ cx n ≈ id
    square 0 = cx²
    square (suc n) = Route.distant n

    fixed : f ▷ f ≈ id → g ∥ f → f ▷ g ▷ f ≈ g
    fixed sq p = trans (sym assoc) (trans (seq (sym p) refl)
      (trans assoc (trans (seq refl sq) right-unit)))

    module Step (n : ℕ) (a : Angle)
                (ih : ∀ b → plain (suc n) a ∥ read n (V (Z b))) where
      outer inner x s z : End (suc (suc (suc n)))
      outer = cx (suc n)
      inner = up (cx n)
      x = CX ⊗ id {suc n}
      s = σ ⊗ id {suc n}
      z = plain (suc (suc n)) a
      diag : Angle → End (suc (suc (suc n)))
      diag b = up (up (compile n (Z b)))
      ii = lift² (square n)
      oo = Route.distant n
      module O = Prior.Around outer oo

      -- Either swap the first two controls or use their XOR to
      -- reduce a parity conjugation to the previous width.
      reduce : ∀ (k : End 2) → (k ⊗ id {suc n}) ▷ (k ⊗ id {suc n}) ≈ id →
               ∀ b → z ∥ ((k ⊗ id {suc n} ▷ inner ▷ k ⊗ id {suc n}) ▷ diag b ▷
                           (k ⊗ id {suc n} ▷ inner ▷ k ⊗ id {suc n}))
      reduce k kk b = change (sym (C₀.pair refl
        (C₀.pair (fixed kk (D.disjoint k (compile n (Z b)))) refl)))
          (product pass (product lower pass))
        where
          module C₀ = Prior.Around (k ⊗ id {suc n}) kk
          pass = D.disjoint k (plain n a)
          lower : z ∥ (inner ▷ diag b ▷ inner)
          lower = change push₃ (lift (ih b))

      single : ∀ b → z ∥ O.wrap (diag b)
      single b = change (seq (Route.by-control n) (seq refl (Route.by-control n)))
                        (reduce σ (swap² n) b)

      xx : x ▷ x ≈ id
      xx = trans (sym interchange) (trans (par cx² left-unit) tensor-id)

      -- Both orders of the two target flips equal the same involution.
      forward : outer ▷ inner ≈ x ▷ inner ▷ x
      forward = trans (seq (Route.triangle n) refl)
        (trans assoc (seq refl (trans assoc
          (seq refl (trans assoc (trans (seq refl ii) right-unit))))))

      backward : inner ▷ outer ≈ x ▷ inner ▷ x
      backward = trans (sym right-unit) (trans (seq refl (sym qq))
        (trans (sym assoc) (trans (seq cancel refl) left-unit)))
        where
          module X₀ = Prior.Around x xx
          qq : (x ▷ inner ▷ x) ▷ (x ▷ inner ▷ x) ≈ id
          qq = trans (sym (X₀.pair refl refl)) (trans (X₀.exchange ii)
                 (trans (seq refl left-unit) xx))
          cancel : (inner ▷ outer) ▷ (x ▷ inner ▷ x) ≈ id
          cancel = trans (seq refl (sym forward)) (Theory.nested Euler ii oo)

      double : ∀ b → z ∥ O.wrap (inner ▷ diag b ▷ inner)
      double b = change (trans (seq refl (trans assoc (seq refl assoc)))
                     (trans (sym assoc) (seq forward (seq refl backward)))) (reduce CX xx b)

      phase : ∀ b → z ∥ O.wrap (up (compile (suc n) (P b)))
      phase b = change (Phase.scalar (suc n) b) (lift (last-pad n a (compile n (Z b))))

      next : ∀ b → z ∥ read (suc n) (V (Z b))
      next b = change (trans (O.exchange expanded) (O.pair refl (O.pair refl refl)))
        (product (phase t₀) (product (single t₀) (double (neg t₀))))
        where
          t₀ = half b
          expanded : up (compile (suc n) (Z b)) ≈ up (compile (suc n) (P t₀)) ▷
                     diag t₀ ▷ inner ▷ diag (neg t₀) ▷ inner
          expanded = trans (sym push) (seq refl (trans (sym push) (seq refl (sym push₃))))

  parity : ∀ n a b → plain (suc n) a ∥ read n (V (Z b))
  parity 0 a b = sym (Two.With.commuteZ A neg half π S Euler b a)
  parity (suc n) a = Step.next n a (parity n a)

  diagonal : (∀ a b → short (Z a) ∥ short (Z b)) →
             ∀ n a b → plain n a ∥ compile n (Z b)
  diagonal base 0 = base
  diagonal base (suc n) a b = product (last-pad n a (compile n (Z (half b))))
    (product (lift (diagonal base n a (half b))) (parity n a (neg (half b))))
