import DropPairs

open Set Function
namespace IU355

variable {A D E : Type} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]
def Borel (R : Setoid A) := MeasurableSet {p : A × A | R.r p.1 p.2}
def Red (R : Setoid A) (S : Setoid D) :=
  ∃ f : A → D, Measurable f ∧ ∀ a b, S.r (f a) (f b) ↔ R.r a b

theorem Red.trans {R : Setoid A} {S : Setoid D} {T : Setoid E} :
    Red R S → Red S T → Red R T := by
  rintro ⟨f,m,e⟩ ⟨g,t,u⟩
  exact ⟨g ∘ f,t.comp m,fun a b => (u _ _).trans (e a b)⟩

def fixed (x : X) : Y := (fun _ => false,x)
theorem fixed_red : Red J1 F :=
  ⟨fixed,measurable_const.prodMk measurable_id,fun _ _ => and_iff_right rfl⟩

theorem tag_red : Red F J1 := ⟨tagged,tagged_cont.measurable,tagged_iff⟩

theorem mJ1 : Borel J1 := by
  let S : Set (X × X) := {p | range p.1 ⊆ range p.2}
  have eq : S = ⋂ i, ⋃ j, {p : X × X | p.1 i = p.2 j} := by
    ext p
    simp only [S,mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h i
      obtain ⟨j,e⟩ := h (mem_range_self i)
      exact ⟨j,e.symm⟩
    · rintro h _ ⟨i,rfl⟩
      obtain ⟨j,e⟩ := h i
      exact ⟨j,e.symm⟩
  have ms : MeasurableSet S := by
    rw [eq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
  have e : {p : X × X | J1.r p.1 p.2} = S ∩ Prod.swap ⁻¹' S :=
    Set.ext fun _ => Set.Subset.antisymm_iff
  unfold Borel
  rw [e]
  exact ms.inter (ms.preimage measurable_swap)

theorem mF : Borel F := by
  have u : MeasurableSet {p : Y × Y | p.1.1 = p.2.1} :=
    measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
  exact u.inter (MeasurableSet.preimage mJ1
    (f := fun p : Y × Y => (p.1.2,p.2.2)) (measurable_fst.snd.prodMk measurable_snd.snd))

theorem mH : MeasurableSet H := by
  have e : H = ⋂ i, ⋂ j, {z : W | (z i).1 = (z j).1 → J1.r (z i).2 (z j).2} := by
    ext z
    simp [H]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (measurable_pi_apply i).fst (measurable_pi_apply j).fst).imp
      (MeasurableSet.preimage mJ1 (f := fun z : W => ((z i).2,(z j).2))
        ((measurable_pi_apply i).snd.prodMk (measurable_pi_apply j).snd))

def single (x : X) : H := ⟨fun _ => fixed x,fun _ _ _ => rfl⟩

theorem single_meas : Measurable single :=
  (measurable_pi_iff.mpr (fun _ => show Measurable fixed from
    measurable_const.prodMk measurable_id)).subtype_mk

end IU355
