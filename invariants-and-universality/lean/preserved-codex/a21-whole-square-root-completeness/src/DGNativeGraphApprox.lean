import DGNativeGraphConsumer
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Decoration
open Filter MeasureTheory Set Function
open scoped ENNReal
noncomputable section
variable [MeasurableSpace Letter] [BorelSpace Letter]

def stabilized (f : Nat → Tape Letter → Letter) (x : Tape Letter) : Letter := by
  classical
  exact if h : ∃ a : Letter, ∀ᶠ n in atTop, f n x = a then h.choose else beginMark

omit [MeasurableSpace Letter] [BorelSpace Letter] in
theorem stabilized_eq {f : Nat → Tape Letter → Letter} {x : Tape Letter} {a : Letter}
    (ha : ∀ᶠ n in atTop, f n x = a) : stabilized f x = a := by
  classical
  unfold stabilized
  rw [dite_eq_left ⟨a,ha⟩]
  have hf := Classical.choose_spec (show ∃ a, ∀ᶠ n in atTop, f n x = a from ⟨a,ha⟩)
  obtain ⟨n,hn,h'n⟩ := (hf.and ha).exists
  exact hn.symm.trans h'n

set_option maxRecDepth 5000 in
theorem stabilized_measurable {f : Nat → Tape Letter → Letter}
    (hf : ∀ n, Measurable (f n)) : Measurable (stabilized f) := by
  classical
  let S (a : Letter) : Set (Tape Letter) := {x | ∀ᶠ n in atTop, f n x = a}
  have hs (a : Letter) : MeasurableSet (S a) := by
    have he : S a = ⋃ N : Nat, ⋂ n : {n : Nat // N ≤ n}, {x | f n.val x = a} := by
      ext x
      simp [S,eventually_atTop]
    rw [he]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (hf n.val) measurable_const
  have hfiber (a : Letter) : MeasurableSet {x | stabilized f x = a} := by
    have he : {x | stabilized f x = a} = S a ∪ (if a = beginMark then (⋃ b, S b)ᶜ else ∅) := by
      ext x
      by_cases h : ∃ a : Letter, ∀ᶠ n in atTop, f n x = a
      · obtain ⟨b,hb⟩ := h
        have hF : x ∈ ⋃ a, S a := mem_iUnion.mpr ⟨b,hb⟩
        rw [mem_ofPred_eq,stabilized_eq hb,mem_union]
        by_cases ha : a=beginMark
        · rw [ite_eq_left ha]
          simp only [mem_compl_iff,not_true_eq_false,hF,or_false]
          exact ⟨fun he => he ▸ hb,fun he => (stabilized_eq hb).symm.trans (stabilized_eq he)⟩
        · rw [ite_eq_right ha]
          simp only [mem_empty_iff_false,or_false]
          exact ⟨fun he => he ▸ hb,fun he => (stabilized_eq hb).symm.trans (stabilized_eq he)⟩
      · have hS : x ∉ ⋃ b, S b := by
          intro hu
          obtain ⟨b,hb⟩ := mem_iUnion.mp hu
          exact h ⟨b,hb⟩
        rw [mem_ofPred_eq,stabilized,dite_eq_right h]
        have he : x ∉ S a := fun ha => h ⟨a,ha⟩
        by_cases ha : a = beginMark
        · rw [ha,ite_eq_left rfl]
          exact ⟨fun _ => Or.inr hS,fun _ => rfl⟩
        · rw [ite_eq_right ha,union_empty]
          exact ⟨fun hh => False.elim (ha hh.symm),fun hh => False.elim (he hh)⟩
    rw [he]
    apply (hs a).union
    split
    · exact (MeasurableSet.iUnion hs).compl
    · exact MeasurableSet.empty
  intro U _
  have he : stabilized f ⁻¹' U = ⋃ b : U, {x | stabilized f x = b.val} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨⟨_,hx⟩,rfl⟩
    · rintro ⟨⟨a,ha⟩,he⟩
      rwa [he]
  rw [he]
  exact MeasurableSet.iUnion fun b => hfiber b.val

theorem approximate_coordinate_graph (η : Measure TapePair) (t : ℤ)
    (f : Nat → Tape Letter → Letter) (hf : ∀ n, Measurable (f n))
    (hfin : (∑' n, η {p | f n p.1 ≠ p.2 t}) ≠ ∞) :
    ∃ F : Tape Letter → Letter, Measurable F ∧ (∀ᵐ p ∂η, F p.1 = p.2 t) := by
  refine ⟨stabilized f,stabilized_measurable hf,?_⟩
  filter_upwards [ae_eventually_notMem hfin] with p hp
  apply stabilized_eq
  filter_upwards [hp] with n hn
  exact Classical.not_not.mp hn
end
end ToralAbC.Nested.Descent.Shift.Paired
