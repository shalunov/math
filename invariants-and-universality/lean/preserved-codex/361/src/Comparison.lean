import Branch
import Depth

namespace SingleRows
open FirstOrder
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {s : Node} {ξ : Ordinal.{0}}

theorem Fits.agree {e : Iso M N} (fit : Fits e s) (ξ : Ordinal.{0}) : Agree M N ξ s := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind ξ ih =>
    exact (agree_iff ..).mpr ⟨fit.atomic, fun η =>
      ⟨fun x => ⟨perm e x, ih _ η.property (fit.cons rfl)⟩,
       fun y => ⟨(perm e).symm y, ih _ η.property (fit.cons ((perm e).apply_symm_apply y))⟩⟩⟩

theorem iso_agree (h : Nonempty (Iso M N)) (ξ : Ordinal.{0}) : Agree M N ξ [] := by
  obtain ⟨e⟩ := h
  exact (show Fits e [] by simp [Fits]).agree ξ

theorem Agree.rank_or_branch (h : Agree M N ξ s) (hs : Schedule s) :
    (∃ a : Acc (Child M N) s, ξ ≤ a.rank ∧ (Set.Iic a.rank).Countable) ∨
    ∃ f, f 0 = s ∧ Chain M N f := by
  by_cases a : Acc (Child M N) s
  · exact Or.inl ⟨a,h.le_rank ⟨hs,h.atomic⟩ a,rank_countable a⟩
  · exact Or.inr (not_acc_iff_exists_descending_chain.mp a)

theorem root_comparison (h : Agree M N ξ []) :
    (∃ w : WellFounded (Child M N), ξ ≤ (w.apply []).rank) ∨ ∃ f, Branch M N f := by
  by_cases hi : Nonempty (Iso M N)
  · exact Or.inr (branch_iff.mpr hi)
  · have w := wf_iff.mpr hi
    exact Or.inl ⟨w,h.le_rank (legal_nil h.atomic) (w.apply [])⟩

end SingleRows
