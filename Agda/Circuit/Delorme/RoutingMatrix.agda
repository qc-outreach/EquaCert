{-# OPTIONS --safe --cubical-compatible #-}

-- Semantics of the ordered expansion. Route a guard through idle wires
-- and check the two directions of CX independently of QC derivability.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.RoutingMatrix (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open CommutativeSemiring S
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Bool.Base using (false ; true)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Product.Base using (_×_)
open import Circuit.Semantics.Matrices S renaming (exchange to interchange)
open import Circuit.Control.BlockControl S using (branch)
open import Circuit.Delorme.Language A neg half π using (Angle ; _≈θ_ ; Z)
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Target A neg half π S as Target
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Permute A neg half π S as Permute
import Circuit.Delorme.Auxiliary as Result
import Circuit.Control.ControlledMatrix S as CM
open Place using (front ; back ; Hguard ; reverse-CX)
open Permute using (perm ; exchange ; row ; col)
open Code using (module C ; module Q)
open C using (id ; box ; _⊗_ ; _▷_)
module Layout = Place.Layout front back

module With (coeff : Q.Coefficients)
            (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (data₀ : Coeff.For.Data coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
  module P = Permute.With coeff Euler data₀ half-neg
  module V = Target.With coeff Euler data₀
  open V.Check using (module M ; module J ; module L ; module K)
  open K.Sem using (eval)
  open J using (_≃_)
  open K.Sem.QS using (image)
  module Semantic = Layout.In _≃_
  module T = C.Theory _≃_

  private
    F : ∀ n → Mat (suc (suc n)) (suc (suc n))
    F n = J.eval (front n)
    G : ∀ n → Mat (suc (suc n)) (suc (suc n))
    G n = J.eval (back n)
    H = image Q.H
    I = δ {1}

    sw² : ∀ n → J.eval (Permute.σ ⊗ id {n} ▷ Permute.σ ⊗ id {n}) ∼ δ
    sw² n = M.trans (M.seq (P.pad-swap n) (P.pad-swap n)) cancel
      where
      cancel : perm n ≫ perm n ∼ δ
      cancel (a ∷ b ∷ x) y = row (perm n) (a ∷ b ∷ x) y

    nested : ∀ {n} (a b c d : Mat n n) → a ≫ d ∼ δ → b ≫ c ∼ δ →
             (a ≫ b) ≫ (c ≫ d) ∼ δ
    nested a b c d outer inner = M.trans (associate a b (c ≫ d))
      (M.trans (M.seq (M.refl {f = a}) (M.trans (M.sym (associate b c d))
        (M.trans (M.seq inner (M.refl {f = d})) (M.left-unit {f = d})))) outer)

    lift² : ∀ {n} (f g : Mat n n) → f ≫ g ∼ δ → (I ⊠ f) ≫ (I ⊠ g) ∼ δ
    lift² {n} f g eq = M.trans (M.sym (interchange I I f g))
      (M.trans (M.par (M.left-unit {f = I}) eq) (M.tensor-id {1} {n}))

    sw : ∀ n → Mat (suc (suc (suc n))) (suc (suc (suc n)))
    sw n = J.eval (Permute.σ ⊗ id {suc n})

    fb : ∀ n → F n ≫ G n ∼ δ
    fb 0 = M.left-unit {f = δ {2}}
    fb (suc n) = nested (I ⊠ F n) (sw n) (sw n) (I ⊠ G n)
      (lift² (F n) (G n) (fb n)) (sw² (suc n))

    bf : ∀ n → G n ≫ F n ∼ δ
    bf 0 = M.left-unit {f = δ {2}}
    bf (suc n) = nested (sw n) (I ⊠ G n) (I ⊠ F n) (sw n)
      (sw² (suc n)) (lift² (G n) (F n) (bf n))

    -- Insert an idle wire immediately after the guard. Move that wire
    -- to the front by swapping the first two indices on both sides.
    Family = ∀ n → Mat (suc (suc n)) (suc (suc n))

    Stretches : Family → Set
    Stretches f = ∀ n x y → f (suc n) (exchange x) (exchange y) ≈ (I ⊠ f n) x y

    step : ∀ f → Stretches f → ∀ n →
           J.eval (Permute.σ ⊗ id {suc n}) ≫ f (suc n) ≫ J.eval (Permute.σ ⊗ id {suc n}) ∼ I ⊠ f n
    step f ok n = M.trans (M.seq s (M.seq (M.refl {f = f (suc n)}) s))
      (λ x y → trans (row (f (suc n) ≫ perm (suc n)) x y)
        (trans (col (f (suc n)) (exchange x) y) (ok n x y)))
      where s = P.pad-swap (suc n)

    raised : ∀ {n} (f g : Mat n n) → I ⊠ (f ≫ g) ∼ (I ⊠ f) ≫ (I ⊠ g)
    raised f g = M.trans (M.par (M.sym (M.left-unit {f = I})) (M.refl {f = f ≫ g})) (interchange I I f g)

    route : ∀ f → Stretches f → ∀ n →
            F (suc n) ≫ f (suc n) ≫ G (suc n) ∼ I ⊠ (F n ≫ f n ≫ G n)
    route f ok n = M.trans (associate l p (h ≫ p ≫ r))
      (M.trans (M.seq (M.refl {f = l})
      (M.trans (M.seq (M.refl {f = p}) (M.sym (associate h p r)))
        (M.trans (M.sym (associate p (h ≫ p) r)) (M.seq (step f ok n) (M.refl {f = r})))))
      (M.sym (M.trans (raised (F n) (f n ≫ G n)) (M.seq (M.refl {f = l}) (raised (f n) (G n))))))
      where
      l = I ⊠ F n
      p = sw n
      h = f (suc n)
      r = I ⊠ G n

    on-H : Family
    on-H n = H ⊠ δ {suc n}

    stretch-H : Stretches on-H
    stretch-H n (a ∷ b ∷ x) (c ∷ d ∷ y) =
      let h = H (b ∷ []) (d ∷ [])
          i = I (a ∷ []) (c ∷ [])
      in trans (*-cong refl (sym (split 1 (suc n) (a ∷ x) (c ∷ y))))
         (trans (sym (*-assoc h i _)) (trans (*-cong (*-comm h i) refl) (*-assoc i h _)))

    move-H : ∀ n → J.eval (Hguard n) ∼ F n ≫ on-H n ≫ G n
    move-H 0 = M.sym (M.trans (M.left-unit {f = on-H 0 ≫ δ}) (M.right-unit {f = on-H 0}))
    move-H (suc n) = M.trans (M.par (M.refl {f = I}) (move-H n)) (M.sym (route on-H stretch-H n))

    on-Z : Family
    on-Z n = branch δ (V.every n (eval (Z π)))

    stretch-Z : Stretches on-Z
    stretch-Z n (a ∷ false ∷ x) (c ∷ false ∷ y) = sym (split 1 (suc n) (a ∷ x) (c ∷ y))
    stretch-Z n (a ∷ false ∷ x) (c ∷ true ∷ y) = sym (zeroʳ _)
    stretch-Z n (a ∷ true ∷ x) (c ∷ false ∷ y) = sym (zeroʳ _)
    stretch-Z n (a ∷ true ∷ x) (c ∷ true ∷ y) = sym (L.parallel (V.every n (eval (Z π))) (a ∷ x) (c ∷ y))

    -- Hadamards on the guard cancel the left factors on both sides
    -- of the upward CX, leaving the ordinary downward definition of CZ.
    turned : ∀ n → Mat (suc (suc n)) (suc (suc n))
    turned n = J.eval (Hguard n ▷ reverse-CX n ▷ Hguard n)

    base : turned 0 ∼ J.eval (Target.cz 0)
    base = M.trans (M.seq (M.refl {f = g}) (associate w (cx ≫ w) g))
      (M.trans (M.seq (M.refl {f = g}) (M.seq (M.refl {f = w}) (associate cx w g)))
      (M.trans (M.sym (associate g w (cx ≫ w ≫ g))) (M.seq l (M.seq (M.refl {f = cx}) r))))
      where
      w = H ⊠ H
      g = H ⊠ I
      cx = image Q.CX
      l : (H ⊠ I) ≫ (H ⊠ H) ∼ I ⊠ H
      l = M.trans (M.sym (interchange H H I H)) (M.par K.D.HH (M.left-unit {f = H}))
      r : (H ⊠ H) ≫ (H ⊠ I) ∼ I ⊠ H
      r = M.trans (M.sym (interchange H H H I)) (M.par K.D.HH (M.right-unit {f = H}))

    place-Z : ∀ n → turned n ∼ F n ≫ on-Z n ≫ G n
    place-Z 0 = M.trans base (M.trans (V.cz-ok 0) (M.sym (M.trans (M.left-unit {f = on-Z 0 ≫ δ}) (M.right-unit {f = on-Z 0}))))
    place-Z (suc n) = M.trans (M.sym (M.trans (raised h (r ≫ h)) (M.seq (M.refl {f = I ⊠ h}) (raised r h))))
      (M.trans (M.par (M.refl {f = I}) (place-Z n)) (M.sym (route on-Z stretch-Z n)))
      where
      h = J.eval (Hguard n)
      r = J.eval (reverse-CX n)

    orient : ∀ n → turned n ∼ F n ≫ J.eval (Target.cz n) ≫ G n
    orient n = M.trans (place-Z n) (M.seq (M.refl {f = F n})
      (M.seq (M.sym (V.cz-ok n)) (M.refl {f = G n})))

    laws : Semantic.Obligations
    laws = record
      { fb = λ n → T.axiom (fb n)
      ; bf = λ n → T.axiom (bf n)
      ; hh = T.axiom K.D.HH
      ; move-H = λ n → T.axiom (move-H n)
      ; orient = λ n → T.axiom (orient n)
      ; symmetry = λ n a → T.axiom (P.symmetry n a) }

  -- The ordered circuit realises the desired block at every width.
  -- No soundness assumption about any equational presentation is used.
  ordered : ∀ n w → J.eval (Layout.ordered n w) ∼ CM.lift n (eval w)
  ordered n w = M.trans (J.sound _≃_ (λ p → p) (Semantic.bridge laws n w))
                        (Result.Theorem.Rotations.semantics A neg half π S coeff Euler data₀ half-neg n w)
