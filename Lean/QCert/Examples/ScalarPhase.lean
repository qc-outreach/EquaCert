import QCert.CompleteOn
import QCert.Quantum.Periods
import QCert.Minimality.Comm

/-! A standalone scalar language with fusion and a full turn as its only rules. -/
noncomputable section
namespace QCert.Examples.ScalarPhase
open Circuit Minimality Quantum
open scoped Real

inductive Gate : ℕ → Type
  | p (a : ℝ) : Gate 0

inductive Rules : CRel Gate
  | add (n : ℕ) (a b : ℝ) : Rules n (g0 (.p a) * g0 (.p b)) (g0 (.p (a+b)))
  | turn (n : ℕ) : Rules n (g0 (.p (2*π))) 1

theorem commute : ScalarsCommute Rules :=
  ScalarsCommute.of_fusion Gate.p (by rintro ⟨a⟩; exact ⟨a, rfl⟩)
    (· + ·) add_comm (fun a b => Derivable.of (.rule (.add 0 a b)))

/-- The structural commutation proof also works for a shifted scalar at any width. -/
theorem move (n : ℕ) (a b : ℝ) :
    Derivable (Lift Rules (n+1)) (g0 (.p a) * shift (g0 (.p b)))
      (shift (g0 (.p b)) * g0 (.p a)) :=
  scalar_comm_of_scalarsCommute commute (.p a) (Gen.gate0 (.p b)).up

def encode (n : ℕ) : List ℝ → Circuit Gate n
  | [] => 1
  | a :: as => g0 (.p a) * encode n as

/-- Completeness for phase lists, including zero wires and the empty word. -/
theorem complete (n : ℕ) :
    CompleteOn (Lift Rules n) (encode n) (fun as => cis as.sum) := by
  let q := (conGen (Lift Rules n)).mk'
  let p := fun a => q (g0 (.p a))
  have turn : p (2*π) = 1 := by
    rw [← map_one q]
    exact (conGen (Lift Rules n)).eq.mpr (Derivable.of (.rule (.turn n)))
  have add (a b : ℝ) : p a * p b = p (a+b) := by
    unfold p
    rw [← map_mul]
    exact (conGen (Lift Rules n)).eq.mpr (Derivable.of (.rule (.add n a b)))
  have norm (as : List ℝ) : q (encode n as) = p as.sum := by
    induction as with
    | nil => exact (map_one q).trans (periodic_unit p turn add cis_zero).symm
    | cons a as ih => rw [encode, map_mul, ih, List.sum_cons]; exact add _ _
  apply CompleteOn.of_quotient
  intro u v e
  exact (norm u).trans ((periodic_eq p turn add e).trans (norm v).symm)

end QCert.Examples.ScalarPhase
