{-# OPTIONS --safe --cubical-compatible #-}

-- Vectorise |i⟩⟨j| as the two indices (i,j). A classical basis state
-- needs just one index. Over ℂ these matrices give computational-basis
-- measurement, re-encoding, dephasing, trace and preparation. The proofs
-- are algebraic identities, without a general CPTP predicate or theorem.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Pilots.Channels (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Bool.Base using (false ; true)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using ([] ; _∷_)
open import Circuit.Semantics.Matrices S
import Circuit.Typed.Diagram
import Circuit.Semantics.Model

module R = CommutativeSemiring S

data Gate : ℕ → ℕ → Set where
  measure : Gate 2 1
  encode  : Gate 1 2
  forget  : Gate 1 0
  dephase : Gate 2 2
  trace   : Gate 2 0
  prepare : Gate 0 2

-- Apply f to |i⟩⟨i| and annihilate both off-diagonal matrix units.
diagonal : ∀ {n} → Mat 1 n → Mat 2 n
diagonal f (false ∷ false ∷ []) = f (false ∷ [])
diagonal f (true  ∷ true  ∷ []) = f (true ∷ [])
diagonal f (false ∷ true  ∷ []) = λ _ → R.0#
diagonal f (true  ∷ false ∷ []) = λ _ → R.0#

embed : Mat 1 2
embed (b ∷ []) = δ (b ∷ b ∷ [])

erase : Mat 1 0
erase _ [] = R.1#

image : ∀ {m n} → Gate m n → Mat m n
image measure = diagonal δ
image encode  = embed
image forget  = erase
image dephase = diagonal embed
image trace   = diagonal erase
image prepare [] = δ (false ∷ false ∷ [])

-- Measuring then applying any classical-input map gives this action.
measured : ∀ {n} (f : Mat 1 n) → diagonal δ ≫ f ∼ diagonal f
measured f (false ∷ false ∷ []) y = select (false ∷ []) (λ x → f x y)
measured f (true  ∷ true  ∷ []) y = select (true ∷ []) (λ x → f x y)
measured f (false ∷ true  ∷ []) y = R.trans (congΣ 1 (λ x → R.zeroˡ (f x y))) (zeroΣ 1)
measured f (true  ∷ false ∷ []) y = R.trans (congΣ 1 (λ x → R.zeroˡ (f x y))) (zeroΣ 1)

open Circuit.Typed.Diagram Gate
data Laws : Rule where
  read-back : Laws (box encode ▷ box measure) id
  re-encode : Laws (box measure ▷ box encode) (box dephase)
  discard   : Laws (box measure ▷ box forget) (box trace)
  normal    : Laws (box prepare ▷ box trace) id
open Theory Laws

module I = Circuit.Semantics.Model.Interpret model Gate image
valid : I.Valid Laws
valid read-back (false ∷ []) y = select (false ∷ false ∷ []) (λ x → image measure x y)
valid read-back (true  ∷ []) y = select (true ∷ true ∷ []) (λ x → image measure x y)
valid re-encode = measured embed
valid discard   = measured erase
valid normal [] [] = select (false ∷ false ∷ []) (λ x → image trace x [])

sound : ∀ {m n} {f g : Circuit m n} → f ≈ g → f I.≃ g
sound = I.sound Laws valid

-- Any process that starts by measuring is insensitive to dephasing.
absorbs : ∀ {n} {f : Circuit 1 n} {g : Circuit 2 n} →
          box measure ▷ f ≈ g → box dephase ▷ g ≈ g
absorbs p = trans (seq (sym (axiom re-encode)) (sym p))
  (trans assoc (trans (seq refl (trans (sym assoc)
    (trans (seq (axiom read-back) refl) left-unit))) p))

idempotent : box dephase ▷ box dephase ≈ box dephase
idempotent = absorbs (axiom re-encode)

trace-preserving : box dephase ▷ box trace ≈ box trace
trace-preserving = absorbs (axiom discard)

prepare-discard : box prepare ▷ box trace ≈ id
prepare-discard = axiom normal

dephase-twice : image dephase ≫ image dephase ∼ image dephase
dephase-twice = sound idempotent

trace-after-dephase : image dephase ≫ image trace ∼ image trace
trace-after-dephase = sound trace-preserving

trace-after-prepare : image prepare ≫ image trace ∼ δ
trace-after-prepare = sound prepare-discard
