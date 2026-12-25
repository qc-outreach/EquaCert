import QCert.Presentation

/-! Completeness for a family of circuits inside a larger presentation. -/

namespace QCert

variable {X A B C : Type*} {Γ : WRel X} {encode : A → Word X} {sem : A → B}

/-- Semantic equality implies derivability on an encoded family. The ambient
presentation need not be complete. Soundness is a separate obligation. -/
def CompleteOn (Γ : WRel X) (encode : A → Word X) (sem : A → B) : Prop :=
  ∀ u v, sem u = sem v → Derivable Γ (encode u) (encode v)

theorem CompleteOn.restrict (h : CompleteOn Γ encode sem) (f : C → A) :
    CompleteOn Γ (encode ∘ f) (sem ∘ f) :=
  fun u v => h (f u) (f v)

/-- Transport completeness when the new semantics reflects equality. -/
theorem CompleteOn.of_reflection (h : CompleteOn Γ encode sem) (obs : A → C)
    (reflects : ∀ u v, obs u = obs v → sem u = sem v) :
    CompleteOn Γ encode obs :=
  fun u v e => h u v (reflects u v e)

/-- It suffices to identify the two words in the presented monoid. -/
theorem CompleteOn.of_quotient
    (h : ∀ u v, sem u = sem v →
      (conGen Γ).mk' (encode u) = (conGen Γ).mk' (encode v)) :
    CompleteOn Γ encode sem :=
  fun u v e => (conGen Γ).eq.mp (h u v e)

theorem IsSubPresentationOf.completeOn {G : Type*} [Group G] {g : X → G}
    (p : IsSubPresentationOf Γ g) (f : A → Word X) :
    CompleteOn Γ f (fun u => FreeMonoid.lift g (f u)) :=
  fun _ _ e => p.complete e

end QCert
