{-# OPTIONS --safe --cubical-compatible #-}

-- Width-local proof of Theorem 3.33. A certificate at width n may
-- depend only on previously established widths and local QC derivations.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Stage (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Nat.Properties using (+-comm)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; cx ; guardZ ; short)
open C using (id ; box ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Placement A neg half π S using (front ; back ; Hguard ; reverse-CX)
open import Circuit.Delorme.Target A neg half π S using (last) renaming (cz to CZ)
open import Circuit.Delorme.Reference A neg half π S using (controlled)
import Circuit.Delorme.Angles as Angles
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.RoutingMatrix as Matrices
import Circuit.Delorme.Local as Local
import Circuit.Delorme.Derivation as Deriv
import Circuit.Control.ControlledMatrix S as CM
import Relation.Binary.PropositionalEquality as Eq

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler using (module T ; module Prior ; module Routing ; QC ; fb ; bf ; ax ; hh ; move-H ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ; right-unit)
  module L = Local.With A neg half π S Euler
  module B = L.B
  module D = L.Base.Target QC
  open Deriv.At A neg half π S using (read)

  record Certified (n : ℕ) : Set where
    field
      derive : ∀ {u v} → u B.≈ v → compile n u ≈ compile n v
      basis : ∀ a → last n ▷ compile n (X a) ▷ last n ≈ compile n (Z a)
      reference : ∀ w → controlled n w ≈ compile n w
      placed : ∀ w → λⁿ n w ≈ controlled n w

    bridge : ∀ w → λⁿ n w ≈ compile n w
    bridge w = trans (placed w) (reference w)

    transfer : ∀ {u v} → u B.≈ v → λⁿ n u ≈ λⁿ n v
    transfer {u} {v} p = trans (bridge u) (trans (derive p) (sym (bridge v)))

  -- No equations for a larger circuit are inputs at width zero.
  module Start (period : τ ≈θ zeroθ) (ar : Angles.With.Arithmetic A neg half π S Euler) where
    module Phase = Angles.With.Proof A neg half π S Euler period ar
    module One = L.Single period Phase.p-label Phase.z-label Phase.z-add

    zero : Certified 0
    zero = record
      { derive = D.Zero.Transfer.derive B.Laws QC One.valid
      ; basis = λ a → L.Had.twice (short (Z a))
      ; reference = λ _ → refl ; placed = λ _ → refl }

  module Proof (coeff : Q.Coefficients)
               (data₀ : Coeff.For.Data A neg half π S coeff Euler)
               (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
    module K = Coeff.For A neg half π S coeff Euler
    module Build = K.Build data₀
    module J = Q.Semantics.I coeff
    module M = Q.Semantics.V coeff

    -- The following implication is useful even if no subsequent width
    -- has been constructed. Its conclusion uses just the encoded QC rules.
    complete : ∀ {n} → Certified n → ∀ u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u ≈ λⁿ n v
    complete {n} cert u v eq = Certified.transfer cert (Build.base
      (CM.reflect n {K.Sem.eval u} {K.Sem.eval v}
        (M.trans (M.sym (ordered n u)) (M.trans eq (ordered n v)))))
      where ordered = Matrices.With.ordered A neg half π S coeff Euler data₀ half-neg

    module Next (n : ℕ) (previous : Certified n)
                (square : cx n ▷ cx n ≈ id)
                (scalar : ∀ a → read n (V (P a)) ≈ read n (U (P a)))
                (orient : Hguard n ▷ reverse-CX n ▷ Hguard n ≈ front n ▷ CZ n ▷ back n)
                (symmetry : ∀ a → front n ▷ controlled (suc n) (R a)
                          ≈ controlled (suc n) (R a) ▷ front n) where
      open Certified previous
      module Change = Prior.Width.At coeff data₀ half-neg n derive
        (L.hh-all (suc n)) square (L.fix-all n) scalar basis
      module Rewrite = Change.Replace reference

      arrange : ∀ w → λⁿ (suc n) w ≈ controlled (suc n) w
      arrange = Routing.next n (fb n) (bf n) (axiom (ax hh)) (move-H n)
                             orient symmetry placed

      -- The Z expansion uses the previous basis change. It requires
      -- neither a sign law nor an echo law at the new width.
      diagonal : ∀ a → λⁿ (suc n) (Z a) ≈ compile (suc n) (Z a)
      diagonal a = trans (arrange (Z a)) (Rewrite.z-ok a)

      private
        pad : ∀ {i j} (q : i Data.Nat.Base.+ 1 Eq.≡ j) {f g : End i} → f ≈ g →
              Eq.subst End q (f ⊗ id {1}) ≈ Eq.subst End q (g ⊗ id {1})
        pad Eq.refl p = par p refl

      -- Extract the parity sign directly from the (zₙ) axiom. At the
      -- first control the corresponding fact is instead derived from (cz).
      sign : half τ ≈θ π → λⁿ (suc n) (Z τ) ≈ id →
             (∀ a b → read n (U b • G a) ≈ read n (G a • U b)) →
             read n (G π • V (Z π)) ≈ read n (U (Z π))
      sign ht turn pass = trans (sym left-unit) (trans (seq (sym twice) refl)
        (trans assoc (trans (seq refl power) right-unit)))
        where
        module MA = Monoid A
        inverse = K.Data.inverse data₀
        period = K.Data.period data₀
        opposite : neg (half τ) ≈θ π
        opposite = MA.trans (MA.sym (MA.identityˡ _))
          (MA.trans (MA.∙-cong (MA.sym (MA.trans (MA.∙-cong MA.refl ht) period)) MA.refl)
          (MA.trans (MA.assoc _ _ _) (MA.trans (MA.∙-cong MA.refl (inverse _)) (MA.identityʳ π))))
        rename : ∀ {a b} → a ≈θ b → compile n (Z a) ≈ compile n (Z b)
        rename e′ = derive (B.axiom (B.zθ e′))
        plus : compile n (Z π) ▷ compile n (Z π) ≈ id
        plus = trans (sym (D.equal (Code.seq n (Z π) (Z π))))
          (trans (derive (B.trans (B.axiom (B.z+ π π)) (B.trans (B.axiom (B.zθ period))
            (B.axiom B.z₀)))) (D.equal (Code.unit n)))
        twice = lift² plus
        power : read n (U (Z π) • G π • V (Z π)) ≈ id
        power = trans (sym assoc) (trans (seq (pass π (Z π)) refl) (trans assoc
          (trans (seq (pad (+-comm (suc n) 1) (sym (rename ht)))
            (seq (par refl (sym (rename ht))) (seq refl (seq (par refl (sym (rename opposite))) refl))))
            (trans (sym (diagonal τ)) turn))))

      advance : D.Slice n → Change.EchoLaw → Certified (suc n)
      advance slice echo = record
        { derive = λ p → D.AtR.transfer n {Lower = B._≈_}
            (D.lift-step n slice derive) derive (Build.Proof.step p)
        ; basis = Change.swap-next echo (L.fix-all (suc n))
        ; reference = Rewrite.word-ok echo
        ; placed = arrange }
