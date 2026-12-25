import Plan

open Set Function Filter
open scoped Topology

namespace LS
variable {J : Type}

/-- Narrow the common base around one point, fixing the scheduled output bit
and one nonzero bit of the translation. -/
theorem protect {D : Finset (J × ℕ)} (t : H D) (ht : t.val ≠ 0)
    (u : (J × ℕ) × ℕ) {V : Set (X J)} (hV : Patch V) :
    ∃ B, IsClopen B ∧ B.Nonempty ∧ B ⊆ V ∧
      (∀ a ∈ B, ∀ b ∈ B, a u.1 u.2 = b u.1 u.2) ∧
      (∃ d ∈ D, ∃ k, t.val d k ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ B, a d k = b d k) := by
  obtain ⟨d, hd⟩ := Function.ne_iff.mp ht
  have hdD : d ∈ D := by
    by_contra hc
    exact hd ((mem_H.mp t.property) d hc)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hd
  obtain ⟨x, hx⟩ := hV.2
  have fix (c : J × ℕ) (i : ℕ) : ∀ᶠ a : X J in 𝓝 x, a c i = x c i := by
    exact (((continuous_apply i).comp (continuous_apply c)).tendsto x)
      ((isOpen_discrete {x c i}).mem_nhds (Set.mem_singleton _))
  obtain ⟨B, ⟨hB,hxB⟩, hsub⟩ := (nhds_basis_isClopen x).mem_iff.mp
    (inter_mem (hV.1.mem_nhds hx) (inter_mem (fix u.1 u.2) (fix d k)))
  refine ⟨B, hB, ⟨x,hxB⟩, fun _ ha => (hsub ha).1,
    fun _ ha _ hb => (hsub ha).2.1.trans (hsub hb).2.1.symm, ?_⟩
  exact ⟨d, hdD, k, hk, fun _ ha _ hb => (hsub ha).2.2.trans (hsub hb).2.2.symm⟩

end LS
