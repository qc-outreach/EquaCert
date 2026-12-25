import QCert.Quantum.Phase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Real full-turn witnesses and the two square roots of unity.
The signed winding difference is split between the two raw labels, so
the period equation can be applied a natural number of times on each.
-/

noncomputable section
namespace QCert.Quantum

open scoped Real Classical

private def winding (a : ℝ) : ℤ := toIcoDiv Real.two_pi_pos 0 a

def leftTurns (a b : ℝ) : ℕ := (winding b - winding a).toNat

def rightTurns (a b : ℝ) : ℕ := (winding a - winding b).toNat

def turns (n : ℕ) (a : ℝ) : ℝ := a + n * (π + π)

theorem turn_zero (a : ℝ) : turns 0 a = a := by
  simp [turns]

theorem turn_next (n : ℕ) (a : ℝ) :
    turns (Nat.succ n) a = turns n a + (π + π) := by
  simp only [turns, Nat.cast_succ]
  ring

private theorem restore (a : ℝ) :
    reduce a + winding a * (2 * π) = a := by
  simpa only [reduce, winding, zsmul_eq_mul] using
    toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 a

theorem representatives (a b : ℝ) (h : cis a = cis b) :
    turns (leftTurns a b) a = turns (rightTurns a b) b := by
  have count : (winding a : ℤ) + (leftTurns a b : ℤ) =
      winding b + (rightTurns a b : ℤ) := by
    unfold leftTurns rightTurns
    omega
  have count' : (winding a : ℝ) + (leftTurns a b : ℝ) =
      (winding b : ℝ) + (rightTurns a b : ℝ) := by exact_mod_cast count
  unfold turns
  linear_combination reduce_eq h - restore a + restore b + (2 * π) * count'

def rootSign (a : ℝ) : Bool := if cis a = 1 then false else true

private theorem roots (a : ℝ) (h : cis a * cis a = 1) :
    cis a = 1 ∨ cis a = -1 := by
  exact sq_eq_one_iff.mp (by rw [pow_two, h])

theorem root_pos (a : ℝ) (h : cis a * cis a = 1) (e : rootSign a = false) :
    cis a = cis 0 := by
  rcases roots a h with ha | ha
  · rw [ha, cis_zero]
  · norm_num [rootSign, ha] at e

theorem root_neg (a : ℝ) (h : cis a * cis a = 1) (e : rootSign a = true) :
    cis a = cis π := by
  rcases roots a h with ha | ha
  · simp [rootSign, ha] at e
  · rw [ha, cis_pi]

/-- Fusion and one full turn suffice to identify all phase representatives. -/
theorem periodic_eq {G : Type*} [Monoid G] (f : ℝ → G) (turn : f (2 * π) = 1)
    (add : ∀ a b, f a * f b = f (a + b)) {a b : ℝ} (h : cis a = cis b) : f a = f b := by
  have move (t : ℝ) (n : ℕ) : f (turns n t) = f t := by
    induction n with
    | zero => rw [turn_zero]
    | succ n ih => rw [turn_next, ← two_mul, ← add, turn, mul_one, ih]
  rw [← move a (leftTurns a b), representatives a b h, move]

theorem periodic_unit {G : Type*} [Monoid G] (f : ℝ → G) (turn : f (2 * π) = 1)
    (add : ∀ a b, f a * f b = f (a + b)) {a : ℝ} (h : cis a = 1) : f a = 1 := by
  exact (periodic_eq f turn add (h.trans cis_two_pi.symm)).trans turn

end QCert.Quantum
