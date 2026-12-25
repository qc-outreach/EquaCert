import QCert.Delorme.Action

/-!
Conjugating a two-wire gate by a swap relabels both wires.
The inner gate may have repeated indices, in which case it acts as the identity.
-/

namespace Delorme

variable {I : Type} [DecidableEq I] {i j : I}

private theorem swap_apply (h : i ≠ j) (f : State I) (s : Bits I) :
    (gatesOp I).swap i j f s = f (s ∘ Equiv.swap i j) := by
  rw [Equiv.swap_comm i j, Equiv.comp_swap_eq_update]
  simp only [gatesOp, if_pos h]

private theorem wrap_swap_apply (h : i ≠ j) (g : Op I) (f : State I) (s : Bits I) :
    wrap ((gatesOp I).swap i j) g f s =
      g (fun t => f (t ∘ Equiv.swap i j)) (s ∘ Equiv.swap i j) := by
  change (gatesOp I).swap i j (g ((gatesOp I).swap i j f)) s = _
  rw [swap_apply h, funext (swap_apply h f)]

private theorem swap_bits_twice (i j : I) (s : Bits I) :
    (s ∘ Equiv.swap i j) ∘ Equiv.swap i j = s := by
  funext k
  simp

theorem swap_wrap_c (h : i ≠ j) (a b : I) :
    wrap ((gatesOp I).swap i j) ((gatesOp I).c a b) =
      (gatesOp I).c (Equiv.swap i j a) (Equiv.swap i j b) := by
  funext f s
  rw [wrap_swap_apply h]
  by_cases hab : a = b
  · subst b
    simp [gatesOp]
    exact congrArg f (swap_bits_twice i j s)
  · have ne := (Equiv.swap i j).injective.ne hab
    by_cases ha : s (Equiv.swap i j a) = 1 <;> by_cases hb : s (Equiv.swap i j b) = 0 <;>
      simp only [gatesOp, if_pos hab, if_pos ne, Function.comp_apply,
        Function.update_comp_equiv, Equiv.symm_swap, swap_bits_twice, ha, hb,
        if_true, if_false, not_false_eq_true, zero_ne_one, one_ne_zero]

theorem swap_wrap_swap (h : i ≠ j) (a b : I) :
    wrap ((gatesOp I).swap i j) ((gatesOp I).swap a b) =
      (gatesOp I).swap (Equiv.swap i j a) (Equiv.swap i j b) := by
  funext f s
  rw [wrap_swap_apply h]
  by_cases hab : a = b
  · subst b
    simp [gatesOp]
    exact congrArg f (swap_bits_twice i j s)
  · rw [swap_apply hab, swap_apply ((Equiv.swap i j).injective.ne hab)]
    apply congrArg f
    funext k
    exact congrArg s (DFunLike.congr_fun (Equiv.symm_trans_swap_trans a b (Equiv.swap i j)) k)

end Delorme
