import DropBorel
import Jump

open Set Function Pins
namespace IU355

abbrev J0 : Setoid C := Setoid.ker (id : C → C)
abbrev J2 := jump J1
abbrev FP := jump F
abbrev FH := restrictE FP H

theorem first_jump : J1 = jump J0 := by
  refine Setoid.ext fun x y => ?_
  have one (a b : X) : Incl J0 a b ↔ range a ⊆ range b := by
    constructor
    · rintro h _ ⟨i,rfl⟩
      obtain ⟨j,e⟩ := h i
      exact ⟨j,Eq.symm e⟩
    · intro h i
      obtain ⟨j,e⟩ := h (mem_range_self i)
      exact ⟨j,e.symm⟩
  exact Set.Subset.antisymm_iff.trans ((one x y).symm.and (one y x).symm)

theorem lift_red {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
    {R : Setoid A} {S : Setoid D} (h : Red R S) : Red (jump R) (jump S) := by
  obtain ⟨f,m,e⟩ := h
  let g (z : ℕ → A) : ℕ → D := fun i => f (z i)
  have inc (z w : ℕ → A) : Incl S (g z) (g w) ↔ Incl R z w :=
    forall_congr' fun i => exists_congr fun j => e (z i) (w j)
  exact ⟨g,measurable_pi_iff.mpr (fun i => m.comp (measurable_pi_apply i)),
    fun z w => (inc z w).and (inc w z)⟩

theorem invariant {z w : W} (h : FP.r z w) : z ∈ H ↔ w ∈ H :=
  ⟨fun a => transfer a h.2,fun b => transfer b h.1⟩

theorem flat_red : Red FH J1 := by
  have m : Measurable flat := by
    refine measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun k => ?_
    simp only [flat,pack]
    split
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _).fst
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _).snd)
  refine ⟨fun z => flat z.val,m.comp measurable_subtype_coe,?_⟩
  intro z w
  change range (flat z.val) = range (flat w.val) ↔ FP.r z.val w.val
  exact ⟨fun e => ⟨flat_reflect z.property w.property e,flat_reflect w.property z.property e.symm⟩,
    fun h => Set.Subset.antisymm (flat_incl h.1) (flat_incl h.2)⟩

theorem single_red : Red J1 FH := by
  refine ⟨single,single_meas,fun x y => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨_,_,e⟩ := h.1 0
    exact e
  · exact ⟨fun _ => ⟨0,rfl,h⟩,fun _ => ⟨0,rfl,J1.symm h⟩⟩

end IU355
#print axioms IU355.first_jump
#print axioms IU355.lift_red
#print axioms IU355.flat_red
#print axioms IU355.single_red
