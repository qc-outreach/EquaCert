import QCert.Delorme.Single

/-!
# Matrix identities for the two branches of a controlled rotation

Conjugation by Z(π) reverses the second half rotation exactly. The scalar in
the definition of Rx matters in this identity and when recovering X and Z.
-/

noncomputable section
namespace Delorme
open scoped Real

def rGate (x : ℝ) : Mat₂ := pGate (-(x / 2)) * xGate x

theorem pGate_apply (x : ℝ) (i j : Fin 2) :
    pGate x i j = if i = j then cis x else 0 := by
  by_cases h : i = j <;> simp [pGate, Matrix.one_apply, h]

private theorem rAdd (a b : ℝ) : rGate a * rGate b = rGate (a + b) := by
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

private theorem reverseR (a : ℝ) :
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

end Delorme
