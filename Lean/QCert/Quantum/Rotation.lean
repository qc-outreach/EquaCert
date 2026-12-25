import QCert.Quantum.Periods

/-!
# Matrix identities for the two branches of a controlled rotation

Conjugation by Z(π) reverses the second half rotation exactly. The scalar in
the definition of Rx matters in this identity and when recovering X and Z.
-/

noncomputable section
namespace QCert.Quantum
open scoped Real

def pGate (a : ℝ) : Mat₂ := cis a • (1 : Mat₂)

/-- √2/2 is the positive Hadamard coefficient. -/
def hadEntry : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem had_square : hadEntry ^ 2 = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hadEntry, div_pow, h]
  norm_num

def hadamard : Mat₂ := !![hadEntry, hadEntry; hadEntry, -hadEntry]

theorem had_basis (a : ℝ) : xGate a = hadamard * (zGate a * hadamard) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, hadamard, zGate, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> rw [had_square] <;> ring

@[simp] theorem pGate_zero : pGate 0 = 1 := by simp [pGate]

@[simp] theorem zGate_zero : zGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zGate]

@[simp] theorem xGate_zero : xGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [xGate, Matrix.one_apply]

theorem pGate_add (a b : ℝ) : pGate a * pGate b = pGate (a + b) := by
  rw [pGate, pGate, pGate, smul_mul_assoc, one_mul, smul_smul, cis_add]

theorem pGate_comm (a : ℝ) (m : Mat₂) : Commute (pGate a) m := by
  show pGate a * m = m * pGate a
  rw [pGate, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem zGate_add (a b : ℝ) : zGate a * zGate b = zGate (a + b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [zGate, Matrix.mul_apply, Fin.sum_univ_two, cis_add]

theorem xGate_basis (a : ℝ) : xGate a = hadamard * zGate a * hadamard := by
  rw [mul_assoc]
  exact had_basis a

theorem hadamard_self : hadamard * hadamard = 1 := by
  simpa only [xGate_zero, zGate_zero, mul_one] using (xGate_basis 0).symm

theorem zGate_basis (a : ℝ) : zGate a = hadamard * xGate a * hadamard := by
  rw [xGate_basis, ← mul_assoc, ← mul_assoc, hadamard_self, one_mul,
    mul_assoc, hadamard_self, mul_one]

theorem xGate_add (a b : ℝ) : xGate a * xGate b = xGate (a + b) := by
  rw [xGate_basis, xGate_basis, xGate_basis, ← mul_assoc, ← mul_assoc,
    mul_assoc _ hadamard hadamard, hadamard_self, mul_one, mul_assoc _ (zGate a),
    zGate_add]

def rGate (x : ℝ) : Mat₂ := pGate (-(x / 2)) * xGate x

theorem pGate_apply (x : ℝ) (i j : Fin 2) :
    pGate x i j = if i = j then cis x else 0 := by
  by_cases h : i = j <;> simp [pGate, h]

theorem rAdd (a b : ℝ) : rGate a * rGate b = rGate (a + b) := by
  unfold rGate
  rw [mul_assoc, (pGate_comm _ _).symm.left_comm, ← mul_assoc, pGate_add,
    xGate_add, add_div, neg_add]

private theorem reverseX (a : ℝ) :
    zGate π * xGate (-a) * zGate π = pGate (-a) * xGate a := by
  rw [pGate, smul_mul_assoc, one_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, zGate, Matrix.mul_apply, Fin.sum_univ_two, ← mul_div_assoc,
      mul_add, mul_sub, ← cis_add] <;> ring

theorem reverseR (a : ℝ) :
    zGate π * rGate (-a) * zGate π = rGate a := by
  unfold rGate
  rw [(pGate_comm _ _).symm.left_comm, mul_assoc (pGate _), reverseX,
    ← mul_assoc, pGate_add, show -(-a / 2) + -a = -(a / 2) by ring]

theorem rPlus (x : ℝ) :
    rGate (x / 2) * zGate π * rGate (-(x / 2)) * zGate π = rGate x := by
  rw [mul_assoc (rGate _) (zGate _), mul_assoc, reverseR, rAdd, add_halves]

theorem rMinus (x : ℝ) : rGate (x / 2) * rGate (-(x / 2)) = 1 := by
  rw [rAdd, add_neg_cancel]
  simp [rGate]

theorem xFromR (x : ℝ) : pGate (x / 2) * rGate x = xGate x := by
  rw [rGate, ← mul_assoc, pGate_add, add_neg_cancel, pGate_zero, one_mul]

theorem zFromR (x : ℝ) :
    pGate (x / 2) * (hadamard * rGate x * hadamard) = zGate x := by
  rw [← mul_assoc, (pGate_comm _ _).left_comm, xFromR, ← zGate_basis]

end QCert.Quantum
