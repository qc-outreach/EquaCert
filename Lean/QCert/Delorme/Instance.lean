import QCert.Delorme.AnalyticModel
import QCert.Delorme.Euler
import QCert.Delorme.Periods

/-!
# Real angles and complex two-by-two matrices

A closed inhabitant of the field list in Typed.Delorme.AnalyticModel.
No choice of Euler coordinates or of phase representatives is left to
the caller. The representative witnesses use the signed winding number.
-/

noncomputable section
namespace Delorme

open scoped Real

/-- √2/2 is the positive Hadamard coefficient. -/
def hadEntry : ℂ := (Real.sqrt 2 : ℂ) / 2

private theorem had_square : hadEntry ^ 2 = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hadEntry, div_pow, h]
  norm_num

def hadamard : Mat₂ := !![hadEntry, hadEntry; hadEntry, -hadEntry]

private theorem had_basis (a : ℝ) : xGate a = hadamard * (zGate a * hadamard) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, hadamard, zGate, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> rw [had_square] <;> ring

private def bit : Bool → Fin 2
  | false => 0
  | true => 1

private theorem compose (f g : Mat₂) (i j : Bool) :
    (f * g) (bit i) (bit j) =
    f (bit i) 0 * g 0 (bit j) + f (bit i) 1 * g 1 (bit j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem convert_euler (a b c s i j k : ℝ) (eq : euler a b c = (s, i, j, k)) :
    xGate a * (zGate b * xGate c) =
      (cis s • (1 : Mat₂)) * (zGate i * (xGate j * zGate k)) := by
  have h := euler_sound a b c
  rw [eq] at h
  simpa only [smul_mul_assoc, one_mul, mul_assoc] using h

/-- The concrete witness, with the ambient mathematical types exposed. -/
def realComplex : AnalyticModel where
  Label := ℝ
  Scalar := ℂ
  Two := Mat₂
  zero := 0
  one := 1
  plus := (· + ·)
  times := (· * ·)
  plusAssoc := add_assoc
  plusComm := add_comm
  plusZero := add_zero
  timesAssoc := mul_assoc
  timesComm := mul_comm
  timesOne := mul_one
  timesZero := mul_zero
  distribute := mul_add
  origin := 0
  pi := π
  add := (· + ·)
  neg := (- ·)
  half := (· / 2)
  chi := cis
  h := hadEntry
  d := -hadEntry
  chiZero := cis_zero
  chiAdd := cis_add
  inverse := add_neg_cancel
  double := fun a => add_halves a
  halfNeg := by intro a; change -a / 2 = -(a / 2); ring
  halfTurn := by change (π + π) / 2 = π; ring
  period := by change cis (π + π) = cis 0; rw [← two_mul, cis_two_pi, cis_zero]
  sign := by change hadEntry * cis π = -hadEntry; simp
  normTop := by change hadEntry * hadEntry + hadEntry * hadEntry = 1; rw [← pow_two, had_square]; ring
  normBottom := by
    change hadEntry * hadEntry + (-hadEntry) * (-hadEntry) = 1
    rw [neg_mul_neg, ← pow_two, had_square]; ring
  orthogonal := by change hadEntry * hadEntry + hadEntry * -hadEntry = 0; ring
  rootSign := Delorme.rootSign
  rootPos := root_pos
  rootNeg := root_neg
  turns := Delorme.turns
  turnZero := turn_zero
  turnNext := turn_next
  leftTurns := Delorme.leftTurns
  rightTurns := Delorme.rightTurns
  representatives := Delorme.representatives
  entry := fun f i j => f (bit i) (bit j)
  mm := (· * ·)
  product := compose
  had := hadamard
  zGate := Delorme.zGate
  xGate := Delorme.xGate
  scalarGate := fun s => cis s • (1 : Mat₂)
  h00 := rfl
  h01 := rfl
  h10 := rfl
  h11 := rfl
  z00 := fun _ => rfl
  z01 := fun _ => rfl
  z10 := fun _ => rfl
  z11 := fun _ => rfl
  p00 := fun _ => rfl
  p01 := fun _ => rfl
  p10 := fun _ => rfl
  p11 := fun _ => rfl
  basis := had_basis
  euler := Delorme.euler
  canonical := by
    intro a b
    change euler a (π + π) b = euler (a + b) (π + π) (π + π)
    rw [← two_mul]
    exact euler_canonical a b
  conversion := convert_euler

end Delorme
