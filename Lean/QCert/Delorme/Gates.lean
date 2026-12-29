import QCert.Quantum.Phase

/-! The four coordinates and singular branches of Delorme's Euler rule. -/
noncomputable section
namespace Delorme
open scoped Real ComplexConjugate Classical
open Complex (I)

export QCert.Quantum (Mat₂ cis zGate xGate cis_eq cis_add cis_neg cis_sub cis_zero
  cis_pi cis_two_pi cis_ne_zero cis_norm cis_eq_iff reduce reduce_mem cis_reduce reduce_eq)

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
