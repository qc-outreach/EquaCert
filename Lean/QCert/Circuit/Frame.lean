import QCert.Circuit.Semantics

/-! A register embedded in a larger one with fixed spectator bits. -/
namespace QCert

structure Frame (d n m : ℕ) where
  wire : Fin n → Fin m
  injective : Function.Injective wire
  put : State d n → State d m
  read : ∀ s i, put s (wire i) = s i
  write : ∀ s i b, Function.update (put s) (wire i) b = put (Function.update s i b)

namespace Frame
variable {d n m k : ℕ}
open Function (update)

def identity (d n : ℕ) : Frame d n n := ⟨id, Function.injective_id, id, fun _ _ => rfl, fun _ _ _ => rfl⟩

def comp (a : Frame d n m) (b : Frame d k n) : Frame d k m where
  wire i := a.wire (b.wire i)
  injective := a.injective.comp b.injective
  put s := a.put (b.put s)
  read s i := by rw [a.read, b.read]
  write s i x := by rw [a.write, b.write]

def bottom (s : State d (n+k)) : Frame d k (n+k) where
  wire i := ⟨i.val, by omega⟩
  injective := by intro i j h; simpa [Fin.ext_iff] using h
  put x := (split d n k).symm (x, (split d n k s).2)
  read x i := by simp [split, i.isLt]
  write x i b := by
    funext j
    by_cases h : j.val < k
    · by_cases eq : j.val = i.val
      · have e : j = ⟨i.val, by omega⟩ := Fin.ext eq
        rw [e]
        simp [split, i.isLt]
      · simp [split, h, Function.update_of_ne, Fin.ext_iff, eq]
    · have ne : j ≠ (⟨i.val, by omega⟩ : Fin (n+k)) := fun e => h (by rw [e]; exact i.isLt)
      rw [Function.update_of_ne ne]
      simp [split, h]

def top (s : State d (n+k)) : Frame d n (n+k) where
  wire i := ⟨k+i.val, by omega⟩
  injective := by intro i j h; simpa [Fin.ext_iff] using h
  put x := (split d n k).symm ((split d n k s).1, x)
  read x i := by simp [split]
  write x i b := by
    funext j
    by_cases h : j.val < k
    · have ne : j ≠ (⟨k+i.val, by omega⟩ : Fin (n+k)) := by
        intro e
        rw [e] at h
        simp at h
      rw [Function.update_of_ne ne]
      simp [split, h]
    · by_cases eq : j.val = k+i.val
      · have e : j = ⟨k+i.val, by omega⟩ := Fin.ext eq
        rw [e]
        simp [split, Function.update, Fin.ext_iff]
      · have neq : j.val - k ≠ i.val := by omega
        simp [split, h, Function.update_of_ne, Fin.ext_iff, eq, neq]

theorem bottom_put (s : State d (n+k)) : (bottom (n:=n) (k:=k) s).put (split d n k s).1 = s :=
  (split d n k).symm_apply_apply s

theorem top_put (s : State d (n+k)) : (top (n:=n) (k:=k) s).put (split d n k s).2 = s :=
  (split d n k).symm_apply_apply s

end Frame
end QCert
