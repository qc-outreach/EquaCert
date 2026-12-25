{-# OPTIONS --safe --cubical-compatible #-}

-- The shared model has a concrete inhabitant Delorme.realComplex in
-- Lean/QCert/Delorme/Instance.lean. This module checks the Agda side
-- of the application. No other proof arguments are needed.
module Typed.DelormeAnalytic where

open import Typed.Delorme.AnalyticModel using (AnalyticModel)
open import Relation.Binary.PropositionalEquality using (cong)
import Typed.Delorme.Scalars as Scalars
import Typed.Delorme.Analytic as Analytic
import Typed.Delorme.Original as Original
import Typed.Delorme.OriginalSemantics as Semantics
import Typed.DelormeQC as QC

module With (m : AnalyticModel) where
  open AnalyticModel m
  open Scalars m using (A ; S ; coeff ; arith)
  open Analytic m using (data₀ ; module K)
  open Original A neg half pi S using (module Theory) renaming (ordered to λⁿ)
  open Theory.T euler using (_≈_)
  open Semantics.Sem A neg half pi S coeff using (module J)

  open QC.Theorem A neg half pi S euler coeff data₀
    (λ a → cong chi (halfNeg a)) arith (cong chi halfTurn)
    public using (semantics ; under-controls ; phase-fusion ; full-turn)
    renaming (theorem3-33 to complete)

  -- Input and output use the actual ordered circuits with primitive swaps.
  theorem3-33 : ∀ n u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u ≈ λⁿ n v
  theorem3-33 = complete
