import HostJump
import HostMarker
import HostFusion

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- The perfect-set step needed in 3.5.3. The marker and all entries
    are continuous on the joint parametrizing space. -/
theorem jump_transversal (F : Setoid X) (below : PrintedInjectiveFirstJumpReduction F)
    (many : ¬ Countable (Quotient F)) :
    ∃ h : (ℕ → Bool) → X, Measurable h ∧ ∀ a b, F.r (h a) (h b) ↔ a = b := by
  obtain ⟨p,mp,s,g,cs,cg,large,hit⟩ := host_marker F below many
  obtain ⟨v,cv,sep⟩ := Fusion.avoid cs cg large
  refine ⟨p ∘ v,mp.comp cv.measurable, fun a b => ⟨fun rel => ?_,fun eq => ?_⟩⟩
  · obtain ⟨i,hi⟩ := hit (v a) (v b) rel
    exact Classical.byContradiction fun ne => sep a b ne i hi
  · subst b
    exact F.refl _

theorem jump_above (F : Setoid X) (below : PrintedInjectiveFirstJumpReduction F)
    (many : ¬ Countable (Quotient F)) :
    ∃ j : InjectiveFirstJumpList → (ℕ → X), Measurable j ∧
      ∀ a b, injectiveFirstJumpSetoid.r a b ↔ (hostJump F).r (j a) (j b) := by
  obtain ⟨h,mh,red⟩ := jump_transversal F below many
  refine ⟨fun a n => h (a.val n),measurable_pi_iff.mpr (fun n =>
    mh.comp ((measurable_pi_apply n).comp measurable_subtype_coe)),?_⟩
  intro a b
  change range a.val = range b.val ↔
    (∀ i, ∃ j, F.r (h (a.val i)) (h (b.val j))) ∧
    (∀ i, ∃ j, F.r (h (b.val i)) (h (a.val j)))
  simp only [red]
  have inc (u v : InjectiveFirstJumpList) :
      range u.val ⊆ range v.val ↔ ∀ i, ∃ j, u.val i = v.val j := by
    constructor
    · intro e i
      obtain ⟨j,hj⟩ := e (mem_range_self i)
      exact ⟨j,hj.symm⟩
    · rintro e _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := e i
      exact ⟨j,hj.symm⟩
  rw [← inc, ← inc, Subset.antisymm_iff]

#print axioms jump_transversal
#print axioms jump_above
end InvariantsUniversality.HomogeneousHost
