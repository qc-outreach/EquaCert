{-# OPTIONS --safe --cubical-compatible #-}

-- Transport the ordered construction of Definition 3.9 into the
-- original gate vocabulary. Only the two-wire implementations of the
-- reverse CX and the wire swap need proofs in the receiving theory.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.OriginalLayout (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm)
open import Data.Product.Base using (_×_)
import Relation.Binary.PropositionalEquality as E
open import Circuit.Delorme.Language A neg half π
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Thesis A neg half π S as Thesis
import Circuit.Delorme.Original A neg half π S as Original
open Original using (module O ; End ; H ; CX ; swap ; rev ; embed ; front ; back ; reverse-CX ; ordered)
open O using (id ; _⊗_ ; _▷_)

module Over (Rules : O.Rule)
            (reverse-ok : O.Theory._≈_ Rules (H ⊗ H ▷ CX ▷ H ⊗ H) rev)
            (swap-ok : O.Theory._≈_ Rules (CX ▷ (H ⊗ H ▷ CX ▷ H ⊗ H) ▷ CX) swap) where
  open O.Theory Rules using (_≈_ ; refl ; seq ; par)

  front-ok : ∀ n → embed (Place.front n) ≈ front n
  front-ok 0 = refl
  front-ok (suc n) = seq (par refl (front-ok n)) (par swap-ok refl)

  back-ok : ∀ n → embed (Place.back n) ≈ back n
  back-ok 0 = refl
  back-ok (suc n) = seq (par swap-ok refl) (par refl (back-ok n))

  reverse-CX-ok : ∀ n → embed (Place.reverse-CX n) ≈ reverse-CX n
  reverse-CX-ok 0 = reverse-ok
  reverse-CX-ok (suc n) = par refl (reverse-CX-ok n)

  -- The phase acts on all but the last wire. Transport the same
  -- width equation on both sides before using tensor congruence.
  pad-ok : ∀ n {f : Code.End (suc n)} {g : End (suc n)} →
           embed f ≈ g → embed (Code.pad n f) ≈ Original.pad n g
  pad-ok n {f} {g} eq = cast (+-comm (suc n) 1)
    where
    cast : ∀ {m} (p : suc n + 1 E.≡ m) →
           embed (E.subst Code.End p (f Code.C.⊗ Code.C.id {1})) ≈
           E.subst End p (g ⊗ id {1})
    cast E.refl = par eq refl

  private
    module Step (n : ℕ) (ih : ∀ w → embed (Thesis.λⁿ n w) ≈ ordered n w) where
      module Old = Thesis.Layout.Successor n (Thesis.λⁿ n)
      module New = Original.Successor n (ordered n)

      placed : ∀ w → embed (Old.placed w) ≈ New.placed w
      placed w = seq (front-ok n) (seq (par refl (ih w)) (back-ok n))

      control-phase : ∀ a → embed (Old.Raw.control-phase a) ≈ New.control-phase a
      control-phase a = pad-ok n (ih (Z a))

      -- The guard Hadamards remain outside the pair of reverse CXs.
      rotation : ∀ a → embed (Old.rotation a) ≈ New.rotation a
      rotation a = seq (placed (R (half a))) (seq refl (seq (reverse-CX-ok n)
                   (seq (placed (R (neg (half a)))) (seq (reverse-CX-ok n) refl))))

      gate : ∀ g → embed (Old.gate g) ≈ New.gate g
      gate (phase a) = control-phase a
      gate (rx a) = rotation a
      gate (x a) = seq (control-phase (half a)) (rotation a)
      gate (z a) = seq (control-phase (half a)) (seq refl (seq (rotation a) refl))

      word : ∀ w → embed (Thesis.λⁿ (suc n) w) ≈ ordered (suc n) w
      word ε = refl
      word [ g ]ʷ = gate g
      word (u • v) = seq (word u) (word v)

  ordered-ok : ∀ n w → embed (Thesis.λⁿ n w) ≈ ordered n w
  ordered-ok 0 w = refl
  ordered-ok (suc n) = Step.word n (ordered-ok n)


module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) =
  Over (Original.Theory.QC Euler)
