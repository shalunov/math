import ClassifiableScott
import HostFusion

/-! The Silver instance needed in the negative branch of §3.5.4.
For a countable invariant roster with uncountable total union we keep the
point and roster together in the parametrization. No reduction of F to
the first jump is assumed. -/

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

theorem classifiable_silver (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (cls : Scott.Classifiable F)
    (many : ¬ Countable (Quotient F)) :
    ∃ h : (ℕ → Bool) → X, Measurable h ∧ ∀ x y, F.r (h x) (h y) ↔ x = y := by
  by_contra none
  apply many
  apply countable_of_invariant_rosters F mF cls
  intro R mR inv
  suffices small : ∀ i, (range (fun x => R x i)).Countable by
    apply (countable_iUnion small).mono
    rintro _ ⟨⟨x,i⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,mem_range_self x⟩
  intro i
  by_contra large
  let _ := upgradeStandardBorel X
  let G (x : X) := (x,R x)
  have mG : Measurable G := measurable_id.prodMk mR
  have graph : AnalyticSet (range G) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mG
  rw [AnalyticSet] at graph
  rcases graph with empty | ⟨p,cp,rp⟩
  · apply large
    apply countable_empty.mono
    rintro _ ⟨x,rfl⟩
    have hx : G x ∈ range G := mem_range_self x
    rw [empty] at hx
    exact hx.elim
  let r := fun a => (p a).2
  let s := fun a => r a i
  have cr : Continuous r := cp.snd
  have cs : Continuous s := (continuous_apply i).comp cr
  have big : ¬ (range s).Countable := by
    intro small
    apply large
    apply small.mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ : G x ∈ range p := by rw [rp]; exact mem_range_self x
    exact ⟨a,congrArg (fun z : X × (ℕ → ℕ → Bool) => z.2 i) ha⟩
  have read (a) : R (p a).1 = r a := by
    obtain ⟨x,hx⟩ : p a ∈ range G := by rw [← rp]; exact mem_range_self a
    unfold r
    rw [← hx]
  obtain ⟨v,cv,avoid⟩ := Fusion.avoid cs cr big
  refine none ⟨fun x => (p (v x)).1,cp.fst.measurable.comp cv.measurable,fun x y =>
    ⟨fun h => ?_, fun e => e ▸ F.refl _⟩⟩
  by_contra ne
  have mem : s (v x) ∈ range (r (v y)) := by
    rw [← read,← inv _ _ h,read]
    exact mem_range_self i
  obtain ⟨j,hj⟩ := mem
  exact avoid x y ne j hj.symm

#print axioms classifiable_silver
end InvariantsUniversality.HomogeneousHost
