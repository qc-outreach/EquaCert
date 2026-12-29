{-# OPTIONS --safe #-}

-- Heunen, Kaarsgaard & Lemonnier, One Rig to Control Them All,
-- Theorem 9 (arXiv:2510.05032). Equality on arrows is pointwise
-- equality on all bit strings. The map on objects sends n to 2ⁿ.
module Circuit.Rig.Isomorphism where

open import Circuit.Rig.Theorem public
open import Circuit.Rig.Span using (invert ; section)
open import Data.Vec.Base using (_++_)
open import Data.Fin.Permutation using (permutation)
open import Relation.Binary.PropositionalEquality as E using (refl ; cong ; trans)
open import Data.Nat.Base using (_^_)
import Data.Nat.Properties as N

private variable
  m n : ℕ

dimension : ∀ n → card n ≡ 2 ^ n
dimension zero = refl
dimension (suc n) rewrite E.sym (dimension n) = cong (card n +_) (E.sym (N.+-identityʳ _))

-- The semantic action preserves tensor on arbitrary input blocks.
on-right : (f : U n) (xs : Bits n) (ys : Bits m) →
           run (pad f m) (xs ++ ys) ≡ run f xs ++ ys
on-right I xs ys = refl
on-right X (a ∷ xs) ys = refl
on-right S (a ∷ b ∷ xs) ys = refl
on-right (L f) (a ∷ xs) ys = cong (a ∷_) (on-right f xs ys)
on-right (C true f) (true ∷ xs) ys = cong (true ∷_) (on-right f xs ys)
on-right (C true f) (false ∷ xs) ys = refl
on-right (C false f) (false ∷ xs) ys = cong (false ∷_) (on-right f xs ys)
on-right (C false f) (true ∷ xs) ys = refl
on-right (f · g) xs ys = trans (cong (run (pad g _)) (on-right f xs ys)) (on-right g (run f xs) ys)

on-left : (g : U m) (xs : Bits n) (ys : Bits m) →
          run (skip n g) (xs ++ ys) ≡ xs ++ run g ys
on-left g [] ys = refl
on-left g (a ∷ xs) ys = cong (a ∷_) (on-left g xs ys)

tensor : (f : U n) (g : U m) (xs : Bits n) (ys : Bits m) →
         run (f ⊗ g) (xs ++ ys) ≡ run f xs ++ run g ys
tensor {n} f g xs ys = trans (cong (run (skip n g)) (on-right f xs ys)) (on-left g (run f xs) ys)

-- Integration with the branch 08 partial-map and control operations.
-- All maps here are total. Neither tests nor ancillas enter the proof.
import Circuit.Semantics.Partial as Partial
import Circuit.Control.BooleanControl as BC
open import Data.Maybe.Base using (just)
open import Data.Vec.Base using (take ; drop)
module Maps = Partial.B

typed : U n → Maps.Map n n
typed f xs = just (run f xs)

typed-seq : (f g : U n) → typed (f · g) Maps.∼ Maps.thenM (typed f) (typed g)
typed-seq f g xs = refl

typed-pos : (f : U n) → typed (C true f) Maps.∼ BC.choose just (typed f)
typed-pos f = agree true f

typed-neg : (f : U n) → typed (C false f) Maps.∼ BC.choose (typed f) just
typed-neg f = agree false f

typed-tensor : (f : U n) (g : U m) → typed (f ⊗ g) Maps.∼ Maps.both (typed f) (typed g)
typed-tensor {n} {m} f g xs =
  trans (cong (typed (f ⊗ g)) (E.sym (Maps.reassemble n m xs)))
        (cong just (tensor f g (take n xs) (drop n xs)))

typed-complete : {f g : U n} → typed f Maps.∼ typed g → f ≈ g
typed-complete h = complete λ xs → unbox (h xs)
  where
  unbox : ∀ {k} {x y : Bits k} → just x ≡ just y → x ≡ y
  unbox refl = refl

tensor-cong : {f g : U n} {u v : U m} → f ≈ g → u ≈ v → (f ⊗ u) ≈ (g ⊗ v)
tensor-cong {f = f} {g} {u} {v} p q = typed-complete λ xs →
  trans (typed-tensor f u xs)
        (trans (Maps.both-cong {f = typed f} {typed g} {typed u} {typed v}
                (λ x → cong just (sound p x)) (λ x → cong just (sound q x)) xs)
               (E.sym (typed-tensor g v xs)))

-- Use actual permutations of bit strings, so the public statement
-- is independent of the chosen internal ordering of the cube.
record Perm (n : ℕ) : Set where
  constructor bij
  field
    to from : Bits n → Bits n
    to-from : ∀ x → to (from x) ≡ x
    from-to : ∀ x → from (to x) ≡ x
open Perm public

twice : (f : U n) → invert (invert f) ≡ f
twice I = refl
twice X = refl
twice S = refl
twice (C a f) = cong (C a) (twice f)
twice (L f) = cong L (twice f)
twice (f · g) = E.cong₂ _·_ (twice f) (twice g)

interpret : U n → Perm n
interpret f = bij (run f) (run (invert f))
  (sound (r ⊙ same (E.sym (twice f)) ∙ section (invert f))) (sound (section f))

number : Perm n → Permutation′ (card n)
number {n} π = permutation (lift-fn (to π)) (lift-fn (from π))
                           (cancel-fn (to π) (from π) (to-from π))
                           (cancel-fn (from π) (to π) (from-to π))
  where
  lift-fn : (Bits n → Bits n) → Ix n → Ix n
  lift-fn f i = index false (f (code n false i))
  cancel-fn : (f g : Bits n → Bits n) → (∀ x → f (g x) ≡ x) → ∀ i → lift-fn f (lift-fn g i) ≡ i
  cancel-fn f g h i = trans
    (cong (index false) (trans (cong f (onto false (g (code n false i)))) (h _)))
    (inverse n false i)

compile : Perm n → U n
compile {n} π = proj₁ (realise n (number π))

correct : (π : Perm n) (xs : Bits n) → run (compile π) xs ≡ to π xs
correct {n} π xs = trans (cong (run (compile π)) (E.sym (onto false xs)))
  (trans (proj₂ (realise n (number π)) (index false xs))
    (trans (onto false (to π (code n false (index false xs)))) (cong (to π) (onto false xs))))

round-trip : (f : U n) → compile (interpret f) ≈ f
round-trip f = complete (correct (interpret f))

respect : (π ρ : Perm n) → (∀ xs → to π xs ≡ to ρ xs) → compile π ≈ compile ρ
respect π ρ h = complete λ xs → trans (correct π xs) (trans (h xs) (E.sym (correct ρ xs)))

-- The family of inverse bijections on hom-sets, using the PROP's
-- derivability setoid on syntax. Serial composition, identity, X,
-- adjacent swap and the two controls are preserved by computation.
record Isomorphism : Set where
  field
    size : ∀ n → card n ≡ 2 ^ n
    preserves-unit : ∀ {n} (x : Bits n) → to (interpret I) x ≡ x
    preserves-seq : ∀ {n} (f g : U n) x →
      to (interpret (f · g)) x ≡ to (interpret g) (to (interpret f) x)
    preserves-x : ∀ a → to (interpret X) (a ∷ []) ≡ not a ∷ []
    preserves-swap : ∀ a b → to (interpret S) (a ∷ b ∷ []) ≡ b ∷ a ∷ []
    preserves-control : ∀ {n} a (f : U n) xs →
      to (interpret (C a f)) xs ≡ branch a (to (interpret f)) xs
    soundness : ∀ {n} {f g : U n} → f ≈ g → ∀ xs → to (interpret f) xs ≡ to (interpret g) xs
    completeness : ∀ {n} {f g : U n} → (∀ xs → to (interpret f) xs ≡ to (interpret g) xs) → f ≈ g
    surjectivity : ∀ {n} (π : Perm n) xs → to (interpret (compile π)) xs ≡ to π xs
    retraction : ∀ {n} (f : U n) → compile (interpret f) ≈ f
    monoidal : ∀ {n m} (f : U n) (g : U m) xs ys →
      to (interpret (f ⊗ g)) (xs ++ ys) ≡ to (interpret f) xs ++ to (interpret g) ys

theorem9 : Isomorphism
theorem9 = record
  { size = dimension
  ; preserves-unit = λ x → refl
  ; preserves-seq = λ f g x → refl
  ; preserves-x = λ a → refl
  ; preserves-swap = λ a b → refl
  ; preserves-control = λ a f x → refl
  ; soundness = sound ; completeness = complete ; surjectivity = correct
  ; retraction = round-trip ; monoidal = tensor }
