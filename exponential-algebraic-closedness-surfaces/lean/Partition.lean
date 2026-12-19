module
public import CurveZeros
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count
variable {ι : Type}
abbrev Pattern (ι : Type) := Finset (Finset ι)

def Groups (s : Finset ι) (P : Pattern ι) : Prop :=
  (∀ u ∈ P, u.Nonempty ∧ u ⊆ s) ∧
    ∀ {G : Type} [AddCommMonoid G] (f : ι → G), (∑ i ∈ s, f i) = ∑ u ∈ P, ∑ i ∈ u, f i

def MinimalSums (P : Pattern ι) (z : ι → ℂ) :=
  ∀ u ∈ P, (∑ i ∈ u, z i) = 0 ∧ ∀ v ⊂ u, v.Nonempty → ∑ i ∈ v, z i ≠ 0

theorem partition (s : Finset ι) (z : ι → ℂ) (h : ∑ i ∈ s, z i = 0) :
    ∃ P, Groups s P ∧ MinimalSums P z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = ∅
    · subst s
      exact ⟨∅,by simp [Groups],by simp [MinimalSums]⟩
    let A := s.powerset.filter fun t => t.Nonempty ∧ ∑ i ∈ t, z i = 0
    have hA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,Finset.nonempty_iff_ne_empty.mpr he,h⟩
    obtain ⟨u,hu,hm⟩ := Finset.exists_minimal (show A.Nonempty from ⟨s,hA⟩)
    obtain ⟨hs,hne,hz⟩ := Finset.mem_filter.mp hu
    have hsub := Finset.mem_powerset.mp hs
    have H : s \ u ⊂ s := by
      refine ⟨Finset.sdiff_subset,fun hi => ?_⟩
      obtain ⟨x,hx⟩ := hne
      exact (Finset.mem_sdiff.mp (hi (hsub hx))).2 hx
    obtain ⟨P,⟨hp,hp'⟩,hmin⟩ := ih _ H (by rw [Finset.sum_sdiff_eq_sub hsub,h,hz,sub_zero])
    have hnu : u ∉ P := by
      intro hu
      obtain ⟨x,hx⟩ := hne
      exact (Finset.mem_sdiff.mp ((hp u hu).2 hx)).2 hx
    refine ⟨insert u P,⟨?_,?_⟩,?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact ⟨hne,hsub⟩
      exact ⟨(hp v hv).1,(hp v hv).2.trans H.1⟩
    · intro G _ f
      rw [Finset.sum_insert hnu,← hp' f,add_comm,Finset.sum_sdiff hsub]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · refine ⟨hz,fun t ht hnt hzt => ht.2 ?_⟩
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.1.trans hsub),hnt,hzt⟩) ht.1
      exact hmin v hv
end EAC.ResultI.Count
end
