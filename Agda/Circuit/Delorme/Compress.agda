{-# OPTIONS --safe --cubical-compatible #-}

-- The composition step of Delorme, Lemma 3.30.  All Euler rewrites
-- happen inside one U or V, hence at one fewer control.
open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Compress (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π
open import Data.Product using (∃ ; _,_)
open import Word.Base using (WRel)

module Reduce (Lower : WRel Gate)
  (z0 : Lower (Z zeroθ) ε)
  (toZXZ : ∀ w → ∃ λ s → ∃ λ a → ∃ λ b → ∃ λ c → Lower w (zxz s a b c))
  (toXZX : ∀ w → ∃ λ s → ∃ λ a → ∃ λ b → ∃ λ c → Lower w (xzx s a b c)) where

  open Layer Lower

  private
    variable
      d e f r : D

    -- Work at the head of a right-associated word, preserving the tail.
    pair : d • e ≈ f → d • e • r ≈ f • r
    pair p = trans (sym assoc) (cong p refl)

    swap : d • e ≈ e • d → d • e • r ≈ e • d • r
    swap p = trans (pair p) assoc

    rest : e ≈ f → d • e ≈ d • f
    rest = cong refl

    -- One parity block needs just a single parity Z between plain words.
    -- The X rotations and the exact scalar survive CX conjugation.
    split : ∀ w → ∃ λ l → ∃ λ t → ∃ λ m →
             V w ≈ U l • V (Z t) • U m
    split w with toXZX w
    ... | s , a , b , c , p = (P s • X a) , b , X c ,
      trans (axiom (vcong p))
      (trans (sym (axiom (vseq _ _)))
      (trans (cong (axiom (vp s)) (sym (axiom (vseq _ _))))
      (trans (rest (cong (axiom (vx a))
                   (trans (sym (axiom (vseq _ _))) (rest (axiom (vx c))))))
             (pair (axiom (useq _ _))))))

    -- Rewrite a parity letter with its trailing word still attached.
    expand : ∀ {w l t j} → V w ≈ U l • V (Z t) • U j →
             V w • r ≈ U l • V (Z t) • U j • r
    expand p = trans (cong p refl) (trans assoc (rest assoc))

    -- Merge the outer factors of an expanded block with their neighbours.
    absorb : ∀ {w l t j} → V w ≈ U l • V (Z t) • U j → ∀ u v →
             U u • V w • U v ≈ U (u • l) • V (Z t) • U (j • v)
    absorb p u v = trans (rest (expand p))
      (trans (pair (axiom (useq _ _))) (rest (rest (axiom (useq _ _)))))

    -- Move the scalar and both outer Zs away from the middle.
    -- The remaining X rotation can be written inside V, so all three
    -- parity factors fuse before we use split again.
    middle : ∀ q s a b c t w →
      V (Z q) • U (zxz s a b c) • V (Z t) • U w ≈
      U (P s • Z a) • V (Z q • X b • Z t) • U (Z c • w)
    middle q s a b c t w =
      trans (rest (sym (pair (axiom (useq _ _)))))
      (trans (swap (axiom (pz q s)))
      (trans (rest (trans (rest (sym (pair (axiom (useq _ _)))))
                          (swap (axiom (zz q a)))))
      (trans (pair (axiom (useq _ _)))
             (rest finish))))
      where
        tail : U (Z c) • V (Z t) • U w ≈ V (Z t) • U (Z c • w)
        tail = trans (swap (sym (axiom (zz t c)))) (rest (axiom (useq _ _)))

        finish : V (Z q) • U (X b • Z c) • V (Z t) • U w ≈
                 V (Z q • X b • Z t) • U (Z c • w)
        finish = trans (rest (sym (pair (axiom (useq _ _)))))
          (trans (rest (cong (sym (axiom (vx b))) tail))
          (trans (rest (pair (axiom (vseq _ _)))) (pair (axiom (vseq _ _)))))

    -- Put a compressed suffix behind one letter.
    ABC : D → Set
    ABC d = ∃ λ a → ∃ λ b → ∃ λ t → ∃ λ c → d ≈ abc a b t c

    transport : d ≈ e → ABC e → ABC d
    transport p (a , b , t , c , q) = a , b , t , c , trans p q

    putU : ∀ w → ABC d → ABC (U w • d)
    putU w (a , b , t , c , p) = a , (w • b) , t , c ,
      trans (rest p) (trans (swap (axiom (gu a w))) (rest (pair (axiom (useq w b)))))

    putZ : ∀ q → ABC d → ABC (V (Z q) • d)
    putZ q (g , w , t , m , p) with toZXZ w
    ... | s , a , b , c , u with split (Z q • X b • Z t)
    ... | l , k , j , v = g , ((P s • Z a) • l) , k , (j • (Z c • m)) ,
      trans (rest p)
      (trans (swap (axiom (gv g (Z q))))
       (rest (trans (rest (cong (axiom (ucong u)) refl))
             (trans (middle q s a b c t m) (absorb v _ _)))))

    put : ∀ letter → ABC d → ABC ([ letter ]ʷ • d)
    put (guard g) (a , b , t , c , p) = (g +θ a) , b , t , c ,
      trans (rest p) (pair (axiom (gseq g a)))
    put (plain w) p = putU w p
    put (parity w) p with split w
    ... | l , t , m , q = transport (expand q) (putU l (putZ t (putU m p)))

    prepend : ∀ d → ABC r → ABC (d • r)
    prepend ε p = transport left-unit p
    prepend [ letter ]ʷ p = put letter p
    prepend (d • e) p = transport assoc (prepend d (prepend e p))

    empty : ABC ε
    empty = zeroθ , ε , zeroθ , ε ,
      sym (trans (cong (axiom gunit)
            (cong (axiom uunit)
             (cong (trans (axiom (vcong z0)) (axiom vunit)) (axiom uunit))))
           (trans left-unit (trans left-unit left-unit)))

  compress : ∀ d → ∃ λ a → ∃ λ b → ∃ λ t → ∃ λ c → d ≈ abc a b t c
  compress d = transport (sym right-unit) (prepend d empty)
