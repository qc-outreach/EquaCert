/-
Copyright (c) 2026 QCert contributors. All rights reserved.
-/
import QCert.Circuit.Eval

/-!
# Pulling functions back along circuit operators

Weighting each output by a function on basis states gives a function on
inputs. For a gate acting on part of a register, only the active wires
need to be summed over.
-/

namespace QCert

variable {R : Type*} [CommRing R] {d n k : ℕ}

/-- Sum a function against the column of an operator at input `s`. -/
def pull (M : Op R d n) (f : State d n → R) (s : State d n) : R :=
  ∑ t, M t s * f t

@[simp] theorem pull_one (f : State d n → R) (s : State d n) :
    pull 1 f s = f s := by
  simp [pull, Matrix.one_apply, ite_mul]

theorem pull_mul (M N : Op R d n) (f : State d n → R) (s : State d n) :
    pull (M * N) f s = pull N (pull M f) s := by
  simp only [pull, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

theorem pull_bottom (M : Op R d k) (f : State d (n + k) → R) (s : State d (n + k)) :
    pull (onBottom M) f s =
      pull M (fun t => f ((split d n k).symm (t, (split d n k s).2))) (split d n k s).1 := by
  rw [pull, ← (split d n k).symm.sum_comp, Fintype.sum_prod_type]
  simp [onBottom_apply, ite_mul, pull]

theorem pull_top (M : Op R d n) (f : State d (n + k) → R) (s : State d (n + k)) :
    pull (onTop k M) f s =
      pull M (fun t => f ((split d n k).symm ((split d n k s).1, t))) (split d n k s).2 := by
  rw [pull, ← (split d n k).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [onTop_apply, ite_mul, pull]

/-- A point indicator recovers the corresponding matrix entry. -/
theorem pull_delta (M : Op R d n) (s t : State d n) :
    pull M (fun k => if k = t then 1 else 0) s = M t s := by
  simp [pull, mul_ite]

end QCert
