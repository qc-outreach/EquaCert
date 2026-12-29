{-# OPTIONS --safe #-}
module Circuit.Rig.Action where
open import Circuit.Rig.Path public
open import Relation.Binary.PropositionalEquality as E using (refl ; cong ; trans)
open import Data.Bool.Properties using (_≟_ ; not-involutive)
open import Relation.Nullary using (yes ; no)
open import Data.Empty using (⊥-elim)
import Data.Vec.Base as V

private variable
  m n : ℕ

live : ∀ a f (xs : Bits n) → run (C a f) (a ∷ xs) ≡ a ∷ run f xs
live false f xs = refl
live true f xs = refl

dead : ∀ a b f (xs : Bits n) → a ≢ b → run (C a f) (b ∷ xs) ≡ b ∷ xs
dead false true f xs _ = refl
dead true false f xs _ = refl
dead false false f xs h = ⊥-elim (h refl)
dead true true f xs h = ⊥-elim (h refl)

toggle-front : (xs : Bits n) → ∀ a → run (front xs) (a ∷ xs) ≡ not a ∷ xs
toggle-front [] a = refl
toggle-front (b ∷ xs) a = cong (run S) (trans (live b (front xs) (a ∷ xs)) (cong (b ∷_) (toggle-front xs a)))

quiet-front : (xs ys : Bits n) → ∀ a → xs ≢ ys → run (front xs) (a ∷ ys) ≡ a ∷ ys
quiet-front [] [] a h = ⊥-elim (h refl)
quiet-front (b ∷ xs) (d ∷ ys) a h with b ≟ d
... | yes refl = cong (run S) (trans (live b (front xs) (a ∷ ys))
                    (cong (b ∷_) (quiet-front xs ys a (λ eq → h (cong (b ∷_) eq)))))
... | no ne = cong (run S) (dead b d (front xs) (a ∷ ys) ne)

toggle-edge : (e : Edge n) → ∀ a → run (gate e) (point e a) ≡ point e (not a)
toggle-edge (top xs) a = toggle-front xs a
toggle-edge (face b e) a = trans (live b (gate e) (point e a)) (cong (b ∷_) (toggle-edge e a))

quiet-edge : (e : Edge n) (xs : Bits n) → (∀ a → point e a ≢ xs) →
             run (gate e) xs ≡ xs
quiet-edge (top ys) (b ∷ xs) h = quiet-front ys xs b (λ eq → h b (cong (b ∷_) eq))
quiet-edge (face a e) (b ∷ xs) h with a ≟ b
... | no ne = dead a b (gate e) xs ne
... | yes refl = trans (live a (gate e) xs)
                    (cong (a ∷_) (quiet-edge e xs (λ d eq → h d (cong (a ∷_) eq))))

-- Restricting an enumeration to its tail preserves both properties.
record Chart (n m : ℕ) : Set where
  constructor chart
  field
    at : Fin m → Bits n
    one : ∀ {i j} → at i ≡ at j → i ≡ j
    next : ∀ {i j} → Next i j → Link (at i) (at j)

open Chart public
tail : Chart n (suc m) → Chart n m
tail A = chart (λ i → at A (s i)) (λ e → remove (one A e)) (λ q → next A (more q))
  where
  remove : ∀ {k} {i j : Fin k} → s i ≡ s j → i ≡ j
  remove refl = refl

cube : ∀ n → Chart n (card n)
cube n = chart (code n false) (inj n false) (walk n false)

open import Examples.Groups.Symmetric.Syntactics public
  using (Gen ; gate₂ ; σ-gate ; _↥ ; _↑ ; Circuit)
open import Examples.Groups.Symmetric.Interpretation public using (⟦_⟧ ; ⟦_⟧ᵍ)
open import Word.Base public using (Word ; [_]ʷ ; ε ; _•_)
open import Data.Fin.Permutation public using (Permutation′ ; _⟨$⟩ʳ_)

letter : Chart n m → Gen m → Edge n
letter A (gate₂ σ-gate) = edge (next A start)
letter A (g ↥) = letter (tail A) g

read : Chart n m → Circuit m → U n
read A ε = I
read A [ g ]ʷ = gate (letter A g)
read A (u • v) = read A u · read A v

import Data.Sum.Base
endpoint : ∀ {x y : Bits n} (t : Link x y) (b : Bool) → point (edge t) b ≡ x Data.Sum.Base.⊎ point (edge t) b ≡ y
endpoint t b with side t ≟ b
... | yes refl = Data.Sum.Base.inj₁ (fst t)
... | no ne = Data.Sum.Base.inj₂ (trans (cong (point (edge t)) (E.sym (other _ _ ne))) (snd t))

where-edge : (A : Chart n m) (g : Gen m) (b : Bool) → ∃ λ i → point (letter A g) b ≡ at A i
where-edge A (gate₂ σ-gate) b with endpoint (next A start) b
... | Data.Sum.Base.inj₁ p = z , p
... | Data.Sum.Base.inj₂ p = s z , p
where-edge A (g ↥) b with where-edge (tail A) g b
... | i , p = s i , p

not-first : ∀ {i : Fin m} → z ≢ s i
not-first ()

not-second : ∀ {i : Fin m} → s z ≢ s (s i)
not-second ()

letter-action : (A : Chart n m) (g : Gen m) (i : Fin m) →
                run (gate (letter A g)) (at A i) ≡ at A (⟦ g ⟧ᵍ ⟨$⟩ʳ i)
letter-action A (gate₂ σ-gate) z =
  trans (cong (run (gate (edge t))) (E.sym (fst t))) (trans (toggle-edge (edge t) (side t)) (snd t))
  where t = next A start
letter-action A (gate₂ σ-gate) (s z) =
  trans (cong (run (gate (edge t))) (E.sym (snd t)))
    (trans (toggle-edge (edge t) (not (side t)))
      (trans (cong (point (edge t)) (not-involutive (side t))) (fst t)))
  where t = next A start
letter-action A (gate₂ σ-gate) (s (s i)) = quiet-edge (edge t) _ off
  where
  t = next A start
  off : ∀ b → point (edge t) b ≢ at A (s (s i))
  off b eq with endpoint t b
  ... | Data.Sum.Base.inj₁ p = not-first (one A (trans (E.sym p) eq))
  ... | Data.Sum.Base.inj₂ p = not-second (one A (trans (E.sym p) eq))
letter-action A (g ↥) z = quiet-edge (letter (tail A) g) _ off
  where
  off : ∀ b → point (letter (tail A) g) b ≢ at A z
  off b eq with where-edge (tail A) g b
  ... | j , p = not-first (one A (trans (E.sym eq) p))
letter-action A (g ↥) (s i) = letter-action (tail A) g i

action : (A : Chart n m) (u : Circuit m) (i : Fin m) →
         run (read A u) (at A i) ≡ at A (⟦ u ⟧ ⟨$⟩ʳ i)
action A ε i = refl
action A [ g ]ʷ i = letter-action A g i
action A (u • v) i = trans (cong (run (read A v)) (action A u i)) (action A v _)
