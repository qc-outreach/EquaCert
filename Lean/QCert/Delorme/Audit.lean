import QCert.Delorme.Instance

/-! Audit the actual witness, not just selected component lemmas. -/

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

open Lean in
run_cmd do
  for decl in [``realComplex, ``euler_sound, ``euler_canonical, ``euler_mem, ``cis_eq_iff] do
    let used ← collectAxioms decl
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on an unexpected axiom {ax}"
    logInfo m!"Checked {decl}, axioms {used}"

end Delorme
