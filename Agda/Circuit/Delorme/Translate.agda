{-# OPTIONS --safe --cubical-compatible #-}

-- Eliminate the forward-CX encoding, including every use of
-- naturality for an implemented swap, into Figure 2 with primitive
-- crossings. The controlled full-turn schema is translated at its
-- own width by the syntactic layout comparison.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Translate (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Nat.Properties using (+-comm ; +-assoc ; +-identityʳ)
open import Data.Product.Base using (_×_)
import Relation.Binary.PropositionalEquality as E
open import Circuit.Delorme.Language A neg half π using (Angle ; Z)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C)
import Circuit.Delorme.Thesis A neg half π S as Old
open import Circuit.Delorme.Original A neg half π S
open O using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.OriginalSwap as Swap
import Circuit.Delorme.OriginalLayout as Layout

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom)
  module Src = Old.Theory Euler
  module D = Src.T

  square : CX ▷ CX ≈ id
  square = trans (seq refl (trans (sym T.left-unit) (seq (sym clean) refl)))
           (trans (axiom (ax (cx-phase τ))) clean)
    where
    clean : phase τ ⊗ id {1} ≈ id
    clean = trans (par (axiom (ax z-period)) refl) T.tensor-id

  open Swap.With A neg half π S Euler square using (reverse-ok ; swap-ok)
  open Layout.With A neg half π S Euler reverse-ok swap-ok public using (ordered-ok)

  cross-ok : ∀ n → embed (Old.cross n) ≈ cross n
  cross-ok 0 = refl
  cross-ok (suc n) = seq (par refl (cross-ok n)) (par swap-ok refl)

  cast : ∀ {i j} (q : i E.≡ j) (f : Code.End i) →
         embed (E.subst Code.End q f) ≈ E.subst End q (embed f)
  cast E.refl f = refl

  structure : ∀ {i j} {f g : C.Circuit i j} → Old.Structural f g → embed f ≈ embed g
  structure (Old.left f) = axiom (wire (left (embed f)))
  structure (Old.right {m} f) = trans (cast (+-identityʳ m) (f C.⊗ C.id {0}))
                                      (axiom (wire (right (embed f))))
  structure (Old.regroup {i} {j} {k} f g t) =
    trans (cast (+-assoc i j k) ((f C.⊗ g) C.⊗ t))
          (axiom (wire (regroup (embed f) (embed g) (embed t))))
  structure Old.involution = trans (seq swap-ok swap-ok) (axiom (wire involution))
  structure (Old.natural {m} f) = trans (seq (cast (+-comm m 1) (f C.⊗ C.id {1})) (cross-ok m))
    (trans (axiom (wire (natural (embed f)))) (seq (sym (cross-ok m)) refl))

  law : ∀ {i j} {f g : C.Circuit i j} → Src.Aᵤ f g → embed f ≈ embed g
  law Src.p = axiom (ax p)
  law (Src.p+ a b) = axiom (ax (p+ a b))
  law Src.z-period = axiom (ax z-period)
  law Src.hh = axiom (ax hh)
  law Src.h = axiom (ax h)
  law (Src.e a b c coords) = axiom (ax (e a b c coords))
  law Src.bg = trans (seq refl reverse-ok) (trans (axiom (ax bg)) (seq (sym swap-ok) refl))
  law (Src.cx-phase a) = axiom (ax (cx-phase a))
  law Src.cz = axiom (ax cz)
  law (Src.zₙ n) = trans (ordered-ok (suc (suc n)) (Z τ)) (axiom (ax (zₙ n)))

  translate : ∀ {i j} {f g : C.Circuit i j} → f D.≈ g → embed f ≈ embed g
  translate (D.axiom (Src.wire q)) = structure q
  translate (D.axiom (Src.ax q)) = law q
  translate D.refl = refl
  translate (D.sym p′) = sym (translate p′)
  translate (D.trans p′ q) = trans (translate p′) (translate q)
  translate (D.seq p′ q) = seq (translate p′) (translate q)
  translate (D.par p′ q) = par (translate p′) (translate q)
  translate D.assoc = T.assoc
  translate D.left-unit = T.left-unit
  translate D.right-unit = T.right-unit
  translate D.tensor-id = T.tensor-id
  translate D.interchange = T.interchange
