import QCert.CompleteOn

/-!
# Induction on distinct controls

The invariant may bundle facts about several targets sharing the same controls.
The step can use all of these facts before the final target is chosen. It must
prove the extended invariant in the given control order.
-/

namespace QCert.Control

variable {I : Type*} {P : List I → Prop}

/-- Local obligations for adding a fresh control at the head of the list. -/
structure Invariant (P : List I → Prop) : Prop where
  start : P []
  step : ∀ {l : List I} {b : I}, P l → l.Nodup → b ∉ l → P (b :: l)

/-- Apply a one-target step with the freshness facts for the shorter list. -/
theorem freshTarget {l : List I} {b t : I} {goal : Prop} (ht : t ∉ b :: l)
    (step : t ∉ l → b ≠ t → goal) : goal :=
  step (List.not_mem_of_not_mem_cons ht) (List.ne_of_not_mem_cons ht).symm

theorem Invariant.holds (inv : Invariant P) (l : List I) (hl : l.Nodup) : P l := by
  induction l with
  | nil => exact inv.start
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    exact inv.step (ih hl) hl hb

/-- Extract a target property, such as faithfulness, at every valid placement. -/
theorem Invariant.complete (inv : Invariant P) (goal : List I → I → Prop)
    (extract : ∀ {l t}, P l → t ∉ l → goal l t)
    (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l) : goal l t :=
  extract (inv.holds l hl) ht

/-- If the invariant identifies equal target words in the quotient, the
controlled encoding is complete on that language at every valid placement. -/
theorem Invariant.completeOn {X A B : Type*} {Γ : WRel X} (inv : Invariant P)
    (encode : List I → I → A → Word X) (sem : A → B)
    (identify : ∀ {l t}, P l → t ∉ l → ∀ u v, sem u = sem v →
      (conGen Γ).mk' (encode l t u) = (conGen Γ).mk' (encode l t v))
    (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l) :
    CompleteOn Γ (encode l t) sem :=
  inv.complete (fun l t => CompleteOn Γ (encode l t) sem)
    (fun d ht => CompleteOn.of_quotient (identify d ht)) l t hl ht

end QCert.Control
