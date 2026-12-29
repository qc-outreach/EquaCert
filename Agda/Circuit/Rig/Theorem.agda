{-# OPTIONS --safe #-}

-- One Rig to Control Them All, Theorem 9. The two sides of the
-- correspondence are explicit programs on all widths including 0.
module Circuit.Rig.Theorem where

open import Circuit.Rig.Action public
open import Circuit.Rig.Span using (span ; section ; invert)
open import Examples.Groups.Symmetric.Syntactics
  using (_VRel,_===_ ; srel ; order ; yang-baxter ; cong↑ ; comm₂)
import Examples.Groups.Symmetric.Completeness as K
import Examples.Groups.Symmetric.Surjectivity as T
import Presentation.Base as P
open import Relation.Binary.PropositionalEquality as E using (refl ; cong ; trans)
open import Data.Sum.Base using (inj₁ ; inj₂)

private variable
  m n : ℕ

same : ∀ {f g : U n} → f ≡ g → f ≈ g
same refl = r

read-shift : (A : Chart n (suc m)) (w : Circuit m) → read A (w ↑) ≡ read (tail A) w
read-shift A ε = refl
read-shift A [ g ]ʷ = refl
read-shift A (w • v) = E.cong₂ _·_ (read-shift A w) (read-shift A v)

-- Every defining relation of the symmetric group has a derivation.
law : (A : Chart n m) {w v : Circuit m} → m VRel, w === v → read A w ≈ read A v
law A (srel order) = inv (edge (next A start))
law A (srel yang-baxter) =
  adjacent (edge t) (edge u) (not (side t)) (side u) (trans (snd t) (E.sym (fst u)))
  where
  t = next A start
  u = next A (more start)
law A (cong↑ {_} {w} {v} p) =
  same (read-shift A w) ∙ law (tail A) p ∙ sym (same (read-shift A v))
law A (comm₂ σ-gate g) = sym (disjoint (edge t) (letter B g) gap)
  where
  t = next A start
  B = tail (tail A)
  gap : ∀ a b → point (edge t) a ≢ point (letter B g) b
  gap a b eq with endpoint t a | where-edge B g b
  ... | inj₁ p | j , q = not-first (one A (trans (E.sym p) (trans eq q)))
  ... | inj₂ p | j , q = not-second (one A (trans (E.sym p) (trans eq q)))

derive : (A : Chart n m) {w v : Circuit m} →
         P._≈_ (_VRel,_===_ m) w v → read A w ≈ read A v
derive A P.refl = r
derive A (P.sym p) = sym (derive A p)
derive A (P.trans p q) = derive A p ∙ derive A q
derive A (P.cong p q) = derive A p ⊙ derive A q
derive A P.assoc = assoc
derive A P.left-unit = il
derive A P.right-unit = ir
derive A (P.axiom p) = law A p

-- Every adjacent pair in a chart has its designated generator.
select : ∀ {i j : Fin m} → Next i j → Gen m
select start = gate₂ σ-gate
select (more h) = select h ↥

selected : (A : Chart n m) {i j : Fin m} (q : Next i j) →
           letter A (select q) ≡ edge (next A q)
selected A start = refl
selected A (more h) = selected (tail A) h

fold : U n → Set
fold {n} f = ∃ λ w → f ≈ read (cube n) w

edge-fold : (e : Edge n) → On false e → fold (gate e)
edge-fold {n} e (i , j , q , a , p , h) = [ select q ]ʷ ,
  same (cong gate (trans (unique e (edge t) a (side t) (trans p (E.sym (fst t)))
                                          (trans h (E.sym (snd t)))) (E.sym (selected (cube n) q))))
  where t = next (cube n) q

normalise : (f : U n) → fold f
normalise {n} = span n false {P = fold}
  (record { mul = λ { (w , p) (v , q) → (w • v) , (p ⊙ q) }
          ; rep = λ { h (w , p) → w , (sym h ∙ p) } })
  (ε , r) edge-fold

complete : {f g : U n} → (∀ xs → run f xs ≡ run g xs) → f ≈ g
complete {n} {f} {g} eq with normalise f | normalise g
... | w , p | v , q = p ∙ derive (cube n) (K.completeness {n = card n} {x = w} {y = v} same-perm) ∙ sym q
  where
  same-perm : ∀ i → ⟦ w ⟧ ⟨$⟩ʳ i ≡ ⟦ v ⟧ ⟨$⟩ʳ i
  same-perm i = one (cube n)
    (trans (E.sym (action (cube n) w i))
    (trans (E.sym (sound p _)) (trans (eq _) (trans (sound q _) (action (cube n) v i)))))

-- Every permutation in Gray coordinates, including the trivial width,
-- is implemented with the same control and X gates.
realise : (n : ℕ) (π : Permutation′ (card n)) →
          ∃ λ f → ∀ i → run f (code n false i) ≡ code n false (π ⟨$⟩ʳ i)
realise n π with T.go (card n) π
... | w , ok = read (cube n) w , λ i → trans (action (cube n) w i) (cong (code n false) (ok i))
