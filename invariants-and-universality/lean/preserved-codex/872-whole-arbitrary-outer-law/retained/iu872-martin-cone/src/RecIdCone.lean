import RecCone

/-! Reassemble the two components of each number in the original pairing. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)

theorem rec_id (o : V) :
    ∃ t, (M.IsFun t M.N M.N ∧ h.TuringLe t o) ∧ ∀ i, M.E i M.N → M.App t i i := by
  obtain ⟨_,hf,ef⟩ := h.rec_left o
  obtain ⟨_,hg,eg⟩ := h.rec_right o
  obtain ⟨t,ht,et⟩ := h.rec_pair hf hg
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨_,_,e,_⟩ := h.unpair_total hi
  exact et (ef e) (eg e) e

end IU872.ZF.Ops.Model
