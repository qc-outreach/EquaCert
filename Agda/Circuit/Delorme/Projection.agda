{-# OPTIONS --safe --cubical-compatible #-}

-- Resolve just the first control bit.  A parity letter conjugates by X
-- when the bit is set.  The guard phase must be retained in that sector.
open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Projection (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π
import Circuit.Delorme.Base A neg half π as Base
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Product.Base using (_×_)

sector : Bool → D → W
sector i ε = ε
sector i (u • v) = sector i u • sector i v
sector i [ plain w ]ʷ = w
sector false [ parity w ]ʷ = w
sector true [ parity w ]ʷ = X π • w • X π
sector false [ guard t ]ʷ = ε
sector true [ guard t ]ʷ = P t

module Project (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module B = Base.WithEuler Euler
  module L = Layer B._≈_
  open B

  record Facts : Set where
    field
      comm : ∀ a b → (a +θ b) ≈θ (b +θ a)
      inverseʳ : ∀ a → (a +θ neg a) ≈θ zeroθ
      period : (π +θ π) ≈θ zeroθ
      flip : ∀ t → X π • Z t • X π ≈ P t • Z (neg t)

  private
    -- Scalars move past arbitrary words, including raw Rx labels.
    slide : ∀ w a → w • P a ≈ P a • w
    slide ε a = trans left-unit (sym right-unit)
    slide [ g ]ʷ a = axiom (central g a)
    slide (u • v) a = trans assoc
      (trans (cong refl (slide v a)) (trans (pair (slide u a)) assoc))

    module Check (facts : Facts) where
      open Facts facts

      xx : X π • X π ≈ ε
      xx = trans (axiom (x+ π π)) (trans (axiom (xθ period)) (axiom x₀))

      negπ : neg π ≈θ π
      negπ = M.trans (M.sym (M.identityˡ _))
        (M.trans (M.∙-cong (M.sym period) M.refl)
        (M.trans (M.assoc _ _ _)
        (M.trans (M.∙-cong M.refl (inverseʳ π)) (M.identityʳ _))))
        where module M = Monoid A

      -- The scalar produced by conjugating Z(π) cancels the guard phase.
      guard-sign : P π • X π • Z π • X π ≈ Z π
      guard-sign = trans (cong refl (flip π))
        (trans (pair (axiom (p+ π π)))
        (trans (cong (trans (axiom (pθ period)) (axiom p₀))
                     (axiom (zθ negπ))) left-unit))

      swapZ : ∀ a b → Z a • Z b ≈ Z b • Z a
      swapZ a b = trans (axiom (z+ a b))
        (trans (axiom (zθ (comm a b))) (sym (axiom (z+ b a))))

      -- Flip Z(a) to P(a) Z(−a) before commuting another diagonal.
      parityZ : ∀ a b → (X π • Z a • X π) • Z b ≈ Z b • X π • Z a • X π
      parityZ a b = trans (cong (flip a) refl)
        (trans assoc (trans (cong refl (swapZ (neg a) b))
          (trans (sym (pass (z b) a)) (cong refl (sym (flip a))))))

      inner : ∀ v → X π • X π • v ≈ v
      inner v = trans (pair xx) left-unit

      parity-compose : ∀ a b →
        (X π • a • X π) • X π • b • X π ≈ X π • (a • b) • X π
      parity-compose a b = trans front
        (cong refl (trans (cong refl (inner (b • X π))) (sym assoc)))

      rule : ∀ {u v} → L.Laws u v → ∀ i → sector i u ≈ sector i v
      rule (L.ucong p) i = p
      rule (L.vcong p) false = p
      rule (L.vcong p) true = cong refl (cong p refl)
      rule L.uunit i = refl
      rule L.vunit false = refl
      rule L.vunit true = trans (cong refl left-unit) xx
      rule L.gunit false = refl
      rule L.gunit true = axiom p₀
      rule (L.useq a b) i = refl
      rule (L.vseq a b) false = refl
      rule (L.vseq a b) true = parity-compose a b
      rule (L.gseq a b) false = left-unit
      rule (L.gseq a b) true = axiom (p+ a b)
      rule (L.gu a b) false = trans right-unit (sym left-unit)
      rule (L.gu a b) true = slide b a
      rule (L.gv a b) false = trans right-unit (sym left-unit)
      rule (L.gv a b) true = slide (X π • b • X π) a
      rule (L.vp a) false = refl
      rule (L.vp a) true = trans (pass (x π) a)
        (trans (cong refl xx) right-unit)
      rule (L.vx a) false = refl
      rule (L.vx a) true = trans (pair (axiom (x+ π a)))
        (trans (cong (axiom (xθ (comm π a))) refl)
        (trans (sym (pair (axiom (x+ a π)))) (trans (cong refl xx) right-unit)))
      rule (L.zz a b) false = swapZ a b
      rule (L.zz a b) true = parityZ a b
      rule (L.pz a b) i = slide (sector i (V (Z a))) b
      rule (L.gperiod p) false = refl
      rule (L.gperiod p) true = axiom (pθ p)
      rule L.sign false = left-unit
      rule L.sign true = guard-sign

  map : Facts → ∀ {u v} → u L.≈ v → ∀ i → sector i u B.≈ sector i v
  map F (L.axiom p) i = Check.rule F p i
  map F L.refl i = refl
  map F (L.sym p) i = sym (map F p i)
  map F (L.trans p q) i = trans (map F p i) (map F q i)
  map F (L.cong p q) i = cong (map F p i) (map F q i)
  map F L.assoc i = assoc
  map F L.left-unit i = left-unit
  map F L.right-unit i = right-unit
