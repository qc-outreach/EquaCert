import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real labels and complex phases for Delorme's Euler rule

Labels are real numbers. Only the four final Euler coordinates are reduced
modulo a full turn. In particular halving always acts on a raw argument.
The first matrix index is the input, so gates multiply in circuit order.
-/

noncomputable section
namespace Delorme

open scoped Real ComplexConjugate Classical
open Complex (I)

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

def cis (a : ℝ) : ℂ := Complex.exp (a * I)

def zGate (a : ℝ) : Mat₂ := !![1, 0; 0, cis a]

def xGate (a : ℝ) : Mat₂ :=
  !![(1 + cis a) / 2, (1 - cis a) / 2; (1 - cis a) / 2, (1 + cis a) / 2]

theorem cis_eq (a : ℝ) : cis a = (Real.cos a : ℂ) + (Real.sin a : ℂ) * I := by
  rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_neg (a : ℝ) : cis (-a) = conj (cis a) := by
  rw [cis_eq, cis_eq]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

theorem cis_sub (a b : ℝ) : cis (a - b) = cis a * conj (cis b) := by
  rw [sub_eq_add_neg, cis_add, cis_neg]

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem cis_pi : cis π = -1 := Complex.exp_pi_mul_I

@[simp] theorem cis_two_pi : cis (2 * π) = 1 := by
  rw [two_mul, cis_add, cis_pi, neg_mul_neg, one_mul]

@[simp] theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem cis_eq_iff {a b : ℝ} :
    cis a = cis b ↔ ∃ k : ℤ, a = b + k * (2 * π) := by
  rw [← Circle.exp_eq_exp]
  exact ⟨fun h => Circle.ext h, fun h => congrArg (fun z : Circle => (z : ℂ)) h⟩

def reduce (a : ℝ) := toIcoMod Real.two_pi_pos 0 a

theorem reduce_mem (a : ℝ) : reduce a ∈ Set.Ico 0 (2 * π) :=
  toIcoMod_mem_Ico' Real.two_pi_pos a

@[simp] theorem cis_reduce (a : ℝ) : cis (reduce a) = cis a := by
  symm
  exact cis_eq_iff.mpr ⟨toIcoDiv Real.two_pi_pos 0 a,
    by simpa only [zsmul_eq_mul, reduce] using (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 a).symm⟩

theorem reduce_eq {a b : ℝ} (h : cis a = cis b) : reduce a = reduce b := by
  obtain ⟨k, hk⟩ := cis_eq_iff.mp h
  rw [hk]
  simpa only [zsmul_eq_mul, reduce] using toIcoMod_add_zsmul Real.two_pi_pos 0 b k

abbrev Angles := ℝ × ℝ × ℝ × ℝ

def normalize (q : Angles) : Angles :=
  (reduce q.1, reduce q.2.1, reduce q.2.2.1, reduce q.2.2.2)

theorem normalize_eq {s i j k s' i' j' k' : ℝ} (hs : cis s = cis s')
    (hi : cis i = cis i') (hj : cis j = cis j') (hk : cis k = cis k') :
    normalize (s, i, j, k) = normalize (s', i', j', k') := by
  simp only [normalize, reduce_eq hs, reduce_eq hi, reduce_eq hj, reduce_eq hk]

/-- Definition 3.6 before reducing coordinates, with the scalar written
using the half-sum p of the input angles. -/
def raw (p : ℝ) (u v : ℂ) : Angles :=
  if v = 0 then (p - u.arg, 2 * u.arg, 0, 0)
  else if u = 0 then (p - v.arg - π / 2, 2 * v.arg, π, 0)
  else
    let t := (I + (‖u / v‖ : ℂ)).arg
    (p - u.arg - t, u.arg + v.arg, 2 * t, u.arg - v.arg)

end Delorme
