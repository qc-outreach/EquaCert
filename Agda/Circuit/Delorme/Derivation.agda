{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Derivation (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; compile ; cx ; guardZ ; short)
open import Circuit.Delorme.Step A neg half π
open import Circuit.Delorme.Expand A neg half π using (expand)
import Circuit.Delorme.Bridge A neg half π as Bridge
import Circuit.Delorme.Coefficients A neg half π S as Coeff

import Circuit.Typed.Words
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Circuit.Delorme.Base A neg half π using (module WithEuler)
open C using (_▷_ ; _⊗_ ; id)
module At (n : ℕ) = Bridge.Decode Q.Gate n (compile n) (cx n) (guardZ n)

-- A basis of auxiliary equations from the proof. Only the local moves
-- are available here. In particular there is NO rule importing all
-- valid lower-width equalities and NO axiom controlling a derivation.
module Basis (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module B = WithEuler Euler
  open At using (read)

  data Rules : C.Rule where
    one : ∀ {u v} → B.Laws u v → Rules (short u) (short v)
    twice : ∀ n → Rules (cx n ▷ cx n) id
    plain-pass : ∀ n a b → Rules (read n (U b • G a)) (read n (G a • U b))
    parity-pass : ∀ n a b → Rules (read n (V b • G a)) (read n (G a • V b))
    scalar : ∀ n a → Rules (read n (V (P a))) (read n (U (P a)))
    axis : ∀ n a → Rules (read n (V (X a))) (read n (U (X a)))
    commuteZ : ∀ n a b → Rules (read n (V (Z a) • U (Z b))) (read n (U (Z b) • V (Z a)))
    sign : ∀ n → Rules (read n (G π • V (Z π))) (read n (U (Z π)))

  module Target (R : C.Rule) where
    module T = C.Theory R
    open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; assoc)
    module AtR (n : ℕ) = Bridge.Interpret Q.Gate R n (compile n) (cx n) (guardZ n)
    module Zero = Circuit.Typed.Words.Interpret Q.Gate Code.atom

    -- To work over a smaller presentation, discharge these local
    -- equations in that presentation. No new induction is needed.
    Admits : Set
    Admits = ∀ {m n} {f g : C.Circuit m n} → Rules f g → f ≈ g

    equal : ∀ {n} {f g : Code.End n} → f ≡ g → f ≈ g
    equal Eq.refl = refl

    -- Tensoring on the right first gives width m + 1. Transport the
    -- padded derivation to the width used by the guard, as in Code.pad.
    private
      padded : ∀ {m k} (e : m + 1 ≡ k) → Code.End m → Code.End k
      padded e f = Eq.subst Code.End e (f ⊗ id {1})

    pad-unit : ∀ {m k} (e : m + 1 ≡ k) {f : Code.End m} →
               f ≈ id → padded e f ≈ id
    pad-unit Eq.refl p = trans (par p refl) T.tensor-id

    private
      pad-seq : ∀ {m k} (e : m + 1 ≡ k) {f g h : Code.End m} →
                f ▷ g ≈ h → padded e f ▷ padded e g ≈ padded e h
      pad-seq Eq.refl p = trans (sym T.interchange) (par p T.left-unit)

      pad-cong : ∀ {m k} (e : m + 1 ≡ k) {f g : Code.End m} →
                 f ≈ g → padded e f ≈ padded e g
      pad-cong Eq.refl p = par p refl

    -- At a fixed width the induction needs only this slice of Rules.
    record Slice (n : ℕ) : Set where
      field
        cx² : cx n ▷ cx n ≈ C.id
        gu : ∀ a b → read n (U b • G a) ≈ read n (G a • U b)
        gv : ∀ a b → read n (V b • G a) ≈ read n (G a • V b)
        vp : ∀ a → read n (V (P a)) ≈ read n (U (P a))
        vx : ∀ a → read n (V (X a)) ≈ read n (U (X a))
        zz : ∀ a b → read n (V (Z a) • U (Z b)) ≈ read n (U (Z b) • V (Z a))
        signπ : read n (G π • V (Z π)) ≈ read n (U (Z π))

    lift-step : ∀ n → Slice n → (∀ {u v} → u B.≈ v → compile n u ≈ compile n v)
              → AtR.Obligations n
    lift-step n ok ih = record
      { lower-unit = equal (Code.unit n)
      ; lower-seq = λ a b → equal (Code.seq n a b)
      ; cx² = Slice.cx² ok
      ; gunit = pad-unit width (trans (ih (B.axiom B.z₀)) (equal (Code.unit n)))
      ; gseq = λ a b → pad-seq width (trans (sym (equal (Code.seq n (Z a) (Z b))))
                                            (ih (B.axiom (B.z+ a b))))
      ; gperiod = λ q → pad-cong width (ih (B.axiom (B.zθ q)))
      ; gu = λ a b → Slice.gu ok a b
      ; gv = λ a b → Slice.gv ok a b
      ; vp = λ a → Slice.vp ok a
      ; vx = λ a → Slice.vx ok a
      ; zz = λ a b → Slice.zz ok a b
      ; pz = commute-scalar
      ; sign = Slice.signπ ok }
      where
      width = +-comm (suc n) 1

      -- Multiplying two CX conjugates removes their adjacent CX pair.
      fuse : ∀ a b → read n (V a • V b) ≈ read n (V (a • b))
      fuse a b = trans assoc (seq refl
          (trans assoc (trans (seq refl remove)
             (trans (sym assoc) (seq merge refl)))))
        where
        remove : cx n ▷ cx n ▷ read n (U b) ▷ cx n ≈ read n (U b) ▷ cx n
        remove = trans (sym assoc) (trans (seq (Slice.cx² ok) refl) T.left-unit)
        merge : read n (U a • U b) ≈ read n (U (a • b))
        merge = trans (sym T.interchange) (par T.left-unit (sym (equal (Code.seq n a b))))

      -- Move P into the same conjugation as Z, commute at the smaller
      -- width, then move P back. No scalar commutation axiom is needed here.
      commute-scalar : ∀ a b → read n (V (Z a) • U (P b)) ≈ read n (U (P b) • V (Z a))
      commute-scalar a b =
        trans (seq refl (sym (Slice.vp ok b)))
        (trans (fuse (Z a) (P b))
        (trans (seq refl (seq (par refl (ih (B.axiom (B.central (z a) b)))) refl))
        (trans (sym (fuse (P b) (Z a))) (seq (Slice.vp ok b) refl))))

    lift : Admits → ∀ n → (∀ {u v} → u B.≈ v → compile n u ≈ compile n v)
         → AtR.Obligations n
    lift ok n = lift-step n record
      { cx² = ok (twice n)
      ; gu = λ a b → ok (plain-pass n a b)
      ; gv = λ a b → ok (parity-pass n a b)
      ; vp = λ a → ok (scalar n a)
      ; vx = λ a → ok (axis n a)
      ; zz = λ a b → ok (commuteZ n a b)
      ; signπ = ok (sign n) }

    module Derive (coeff : Q.Coefficients)
                  (data₀ : Coeff.For.Data coeff Euler)
                  (lemmas : Admits) where
      module Build = Coeff.For.Build coeff Euler data₀

      -- The recursion always decreases the number of controls. Only
      -- the *plain* zero-control case uses the Euler axiom directly.
      induction : ∀ n {u v} → u B.≈ v → compile n u ≈ compile n v
      induction 0 = Zero.Transfer.derive B.Laws R (λ p → lemmas (one p))
      induction (suc n) p =
        AtR.transfer n {Lower = B._≈_} (lift lemmas n (induction n)) (induction n)
          (Build.Proof.step p)
