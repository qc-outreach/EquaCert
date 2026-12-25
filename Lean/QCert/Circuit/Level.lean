import QCert.Circuit.Semantics
import QCert.Matrix.Level

/-! Embedding a local matrix into a chosen set of computational basis states. -/
namespace QCert

variable {R : Type*} [CommRing R] {d k m : ℕ}

/-- An injective choice of basis states preserves and reflects exact equality,
including the scalar phase. The choice need not be contiguous. -/
theorem ofMat_level_injective {f : Fin m → Fin (d ^ k)} (hf : Function.Injective f) :
    Function.Injective (fun M : Matrix (Fin m) (Fin m) R =>
      ofMat (d := d) (k := k) (levelMat f M)) := by
  intro M N e
  apply Matrix.ext
  intro i j
  let row : Fin m → State d k := fun l => finFunctionFinEquiv.symm (f l)
  have h := congrArg (fun A : Op R d k => A (row i) (row j)) e
  change levelMat f M (finFunctionFinEquiv (row i)) (finFunctionFinEquiv (row j)) =
    levelMat f N (finFunctionFinEquiv (row i)) (finFunctionFinEquiv (row j)) at h
  simpa only [row, Equiv.apply_symm_apply, levelMat_apply_apply hf] using h

end QCert
