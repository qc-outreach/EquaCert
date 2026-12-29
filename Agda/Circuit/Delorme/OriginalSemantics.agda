{-# OPTIONS --safe --cubical-compatible #-}

-- The structural crossing exchanges the two basis indices. Check the
-- ordered construction using this interpretation directly, independently
-- of any derivability or soundness hypothesis on the QC equations.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.OriginalSemantics (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open CommutativeSemiring S
open import Data.Bool.Base using (false ; true)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Product.Base using (_×_)
open import Circuit.Semantics.Matrices S using (B ; Mat ; δ ; _≫_ ; _∼_ ; model)
open import Circuit.Semantics.Model using (module Interpret)
open import Circuit.Delorme.Language A neg half π using (Angle ; _≈θ_)
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Permute A neg half π S as Permute
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Thesis A neg half π S as Thesis
import Circuit.Delorme.Reference A neg half π S as Ref
import Circuit.Delorme.OriginalLayout A neg half π S as Layout
open import Circuit.Delorme.Original A neg half π S
  using (module O ; Alphabet ; baseGate ; crossing ; embed ; rev ; ordered)
open Code using (module C ; module Q)
open Permute using (perm ; exchange ; row ; read-row)

module Sem (coeff : Q.Coefficients) where
  module QS = Q.Semantics coeff
  module M = QS.V
  module Old = QS.I

  image : ∀ {i j} → Alphabet i j → Mat i j
  image (baseGate g) = QS.image g
  image crossing = perm 0

  module J = Interpret model Alphabet image

  embed-ok : ∀ {i j} (f : C.Circuit i j) → J.eval (embed f) ∼ Old.eval f
  embed-ok C.id = M.refl
  embed-ok (C.box g) = M.refl
  embed-ok (f C.▷ g) = M.seq (embed-ok f) (embed-ok g)
  embed-ok (f C.⊗ g) = M.par (embed-ok f) (embed-ok g)

  private
    cx = QS.image Q.CX
    down : B 2 → B 2
    down (false ∷ v) = false ∷ v
    down (true ∷ false ∷ []) = true ∷ true ∷ []
    down (true ∷ true ∷ []) = true ∷ false ∷ []

    entry : ∀ x y → cx x y ≈ δ (down x) y
    entry (false ∷ i) (false ∷ j) = refl
    entry (false ∷ i) (true ∷ j) = refl
    entry (true ∷ false ∷ []) (false ∷ j) = refl
    entry (true ∷ true ∷ []) (false ∷ j) = refl
    entry (true ∷ false ∷ []) (true ∷ false ∷ []) = refl
    entry (true ∷ false ∷ []) (true ∷ true ∷ []) = refl
    entry (true ∷ true ∷ []) (true ∷ false ∷ []) = refl
    entry (true ∷ true ∷ []) (true ∷ true ∷ []) = refl

    act : ∀ (f : Mat 2 2) → cx ≫ f ∼ (λ x y → f (down x) y)
    act f = M.trans (M.seq entry (M.refl {f = f})) (read-row down f)

    braid : ∀ x y → δ (down (exchange (down x))) y ≈ perm 0 (down (exchange x)) y
    braid (false ∷ false ∷ []) y = refl
    braid (false ∷ true ∷ []) y = refl
    braid (true ∷ false ∷ []) y = refl
    braid (true ∷ true ∷ []) y = refl

  -- Both circuits act by the same permutation on all four basis vectors.
  reverse : cx ≫ perm 0 ≫ cx ∼ J.eval rev
  reverse x y = trans (act (perm 0 ≫ cx) x y)
    (trans (row cx (down x) y) (trans (entry (exchange (down x)) y)
    (trans (braid x y) (sym (trans (row (cx ≫ perm 0) x y)
                                  (act (perm 0) (exchange x) y))))))

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
  open Sem coeff public
  module P = Permute.With coeff Euler data₀ half-neg

  private
    module Raw = Ref.Presentation.In Euler Old._≃_
    module Down = Raw.Around Thesis.CX (Raw.T.axiom (QS.checked Q.CXCX))
    module T = O.Theory J._≃_

    -- Conjugate the three-CX swap by CX to isolate the upward CX.
    turn : Old.eval (Place.reverse-CX 0) ∼ J.eval rev
    turn = M.trans (M.sym (Old.sound Old._≃_ (λ p → p) (Down.twice (Place.reverse-CX 0))))
      (M.trans (M.seq same (M.seq P.sigma-OK same)) reverse)
      where same = M.refl {f = QS.image Q.CX}

    module Transfer = Layout.Over J._≃_ (T.axiom turn) (T.axiom P.sigma-OK)

  ordered-ok : ∀ n w → J.eval (ordered n w) ∼ Old.eval (Thesis.λⁿ n w)
  ordered-ok n w = M.trans (M.sym (J.sound J._≃_ (λ p → p) (Transfer.ordered-ok n w)))
                           (embed-ok (Thesis.λⁿ n w))
