import QCert.Examples.ScalarPhase
import QCert.Delorme.EquaCert

/-! Audit both the closed theorem and the concrete analytic witness. -/

namespace Delorme

-- Keep the interpretation concrete. These checks fail if a different
-- carrier, phase character or Euler map is silently substituted.
example : realComplex.Label = ℝ := rfl
example : realComplex.Scalar = ℂ := rfl
example : realComplex.Two = Matrix (Fin 2) (Fin 2) ℂ := rfl
example : realComplex.chi = cis := rfl
example : realComplex.half = fun a : ℝ => a / 2 := rfl
example : realComplex.pi = Real.pi := rfl
example : realComplex.euler = euler := rfl

example : realComplex.zero = (0 : ℂ) := rfl
example : realComplex.one = (1 : ℂ) := rfl
example : realComplex.plus = fun x y : ℂ => x + y := rfl
example : realComplex.times = fun x y : ℂ => x * y := rfl
example : realComplex.origin = (0 : ℝ) := rfl
example : realComplex.add = fun x y : ℝ => x + y := rfl
example : realComplex.neg = fun x : ℝ => -x := rfl
example : realComplex.h = (Real.sqrt 2 : ℂ) / 2 := rfl
example : realComplex.d = -hadEntry := rfl
example : realComplex.mm = fun x y : Mat₂ => x * y := rfl
example : realComplex.had = hadamard := rfl
example : realComplex.zGate = zGate := rfl
example : realComplex.xGate = xGate := rfl
example : realComplex.scalarGate = pGate := rfl
example (f : Mat₂) : realComplex.entry f false false = f 0 0 := rfl
example (f : Mat₂) : realComplex.entry f false true = f 0 1 := rfl
example (f : Mat₂) : realComplex.entry f true false = f 1 0 := rfl
example (f : Mat₂) : realComplex.entry f true true = f 1 1 := rfl

-- A full turn becomes a relative phase under a positive control.
open scoped Real in
example (n : ℕ) : Derivable (ordered n (.rx (2 * π))) (ordered n (.scalar π)) := by
  apply theorem3_33_fin
  apply TargetWord.controlled_iff.mpr
  have x : xGate (2 * π) = 1 := by
    simpa only [xGate, cis_zero, cis_two_pi] using xGate_zero
  rw [TargetWord.matrix, TargetWord.matrix, x, mul_one, mul_div_cancel_left₀ _ (by norm_num)]
  simp [pGate, cis_neg]

example (n : ℕ) (a b : ℝ) :
    Derivable (ordered n (.seq (.z a) (.z b))) (ordered n (.z (a+b))) := by
  apply theorem3_33_fin
  exact TargetWord.controlled_iff.mpr (zGate_add a b)

-- collectAxioms cannot detect extra hypotheses quantified in a type.
-- Require the closed statement as well as the dependency audit.
example : ∀ (n : ℕ) (u v : TargetWord),
    denote (ordered n u) = denote (ordered n v) →
    QCert.Derivable Equation (ordered n u) (ordered n v) := theorem3_33_exact

example (n : ℕ) : QCert.CompleteOn Equation (ordered n) (fun w => denote (ordered n w)) :=
  theorem3_33_exact n

-- End-to-end native PROP and operator types, with no auxiliary premises.
example (n : ℕ) (u v : TargetWord)
    (h : Placement.matrix (Placement.route (ordered n u)) =
      Placement.matrix (Placement.route (ordered n v))) :
    Placement.theory.Proves (n+1) (Placement.route (ordered n u)) (Placement.route (ordered n v)) :=
  Placement.complete (controlWires_nodup n) (last_not_control n) u v h

open Placement in
example : ∀ (n : ℕ) (u v : TargetWord),
    ops.eval (n+1) (circuit n u) = ops.eval (n+1) (circuit n v) →
    theory.Proves (n+1) (circuit n u) (circuit n v) := theorem3_33_native

-- Pin the transpose convention on every routed word, including spectator wires.
example (n : ℕ) (w : Circuit (Fin n)) :
    (Placement.ops.eval n (Placement.route w)).transpose = denote w :=
  Placement.eval_route_eq w

#check theorem3_33_exact
#check Placement.theorem3_33_native

open Lean in
run_cmd do
  -- Direct invocation re-reads the Agda source even with cached imports.
  unless sharedSource == (include_str "../../../Agda/Circuit/Delorme/AnalyticModel.agda") do
    throwError "Stale analytic interface. Rebuild QCert.Delorme.AnalyticModel."
  for decl in [``Placement.theorem3_33_native, ``Placement.complete_native,
      ``Placement.completeOn, ``Placement.agrees, ``Placement.eval_route_eq,
      ``completeOrdered, ``QCert.Control.complete_of_sectors,
      ``QCert.Control.Controlled.toLevel, ``Placement.complete, ``Placement.matrix_route,
      ``Placement.route_derivation,
      ``QCert.Examples.ScalarPhase.complete, ``QCert.Examples.ScalarPhase.move,
      ``QCert.Minimality.comm_apart_of_scalarsCommute, ``theorem3_33_exact, ``theorem3_33_compiled,
      ``denote_ordered_level, ``eval_compile,
      ``theorem3_33_fin, ``theorem3_33, ``completeOnTarget, ``realComplex,
      ``euler_sound, ``euler_canonical, ``euler_mem, ``cis_eq_iff] do
    let used ← collectAxioms decl
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on an unexpected axiom {ax}"
    logInfo m!"Checked {decl}, axioms {used}"

end Delorme
