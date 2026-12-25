import IUGregoryActualHCHullNatPresentation

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace CountableActualHCPresentation

variable {H : Set ActualHC} (N : CountableActualHCPresentation H)

/-- The actual ranks of a countable transitive HC presentation
form one countably infinite ordered family. Nat indexes that
order, not the ordinary Nat comparison. -/
def RankSet : Set Ordinal.{1} := range (fun a=>HCUniverse.rank (N.value a))

theorem rankEnumeration_exists : Nonempty (ℕ≃N.RankSet) := by
  let : Countable N.RankSet := (Set.countable_range (fun a=>HCUniverse.rank (N.value a))).to_subtype
  let g (n : ℕ) : N.RankSet := ⟨HCUniverse.rank (N.value (N.numAddress n)),⟨_,rfl⟩⟩
  have strict : StrictMono g := by
    intro i j hij
    change HCUniverse.rank (N.value (N.numAddress i))<HCUniverse.rank (N.value (N.numAddress j))
    rw [N.numeral_read,N.numeral_read]
    exact HCUniverse.rank_strict _ _ ((HCUniverse.mem_natCode_iff j).mpr ⟨i,hij,rfl⟩)
  let : Infinite N.RankSet := Infinite.of_injective g strict.injective
  exact nonempty_equiv_of_countable

noncomputable def rankAddress (e : ℕ≃N.RankSet) (a : ℕ) : ℕ := e.symm ⟨HCUniverse.rank (N.value a),⟨a,rfl⟩⟩

theorem rankAddress_read (e : ℕ≃N.RankSet) (a : ℕ) :
    (e (N.rankAddress e a)).val=HCUniverse.rank (N.value a) :=
  congrArg Subtype.val (e.apply_symm_apply _)

noncomputable def code (e : ℕ≃N.RankSet) : RawOmegaRankCode :=
  ⟨N.memBits,N.numAddress,N.omegaAddress,N.rankAddress e,fun a b=>decide ((e a).val≤(e b).val)⟩

theorem code_le (e : ℕ≃N.RankSet) (a b : ℕ) :
    (N.code e).LEread a b ↔ (e a).val≤(e b).val := by
  simp [code,RawOmegaRankCode.LEread]

theorem code_lt (e : ℕ≃N.RankSet) (a b : ℕ) :
    (N.code e).LTread a b ↔ (e a).val<(e b).val := by
  rw [lt_iff_le_not_ge]
  exact and_congr (N.code_le e a b) (not_congr (N.code_le e b a))

theorem code_order (e : ℕ≃N.RankSet) : (N.code e).IsRankOrder := by
  refine ⟨fun a=>(N.code_le e a a).mpr le_rfl,?_,?_,?_⟩
  · exact fun a b c h₁ h₂=>(N.code_le e a c).mpr (le_trans ((N.code_le e a b).mp h₁) ((N.code_le e b c).mp h₂))
  · exact fun a b h₁ h₂=>e.injective (Subtype.ext (le_antisymm ((N.code_le e a b).mp h₁) ((N.code_le e b a).mp h₂)))
  · intro a b
    exact (le_total (e a).val (e b).val).elim
      (fun h=>Or.inl ((N.code_le e a b).mpr h)) (fun h=>Or.inr ((N.code_le e b a).mpr h))

theorem rank_up (e : ℕ≃N.RankSet) (a b : ℕ) (h : (N.code e).R a b) :
    (N.code e).LTread ((N.code e).rank a) ((N.code e).rank b) := by
  apply (N.code_lt e _ _).mpr
  exact (show (e (N.rankAddress e a)).val<(e (N.rankAddress e b)).val by
    rw [N.rankAddress_read,N.rankAddress_read]
    exact HCUniverse.rank_strict _ _ ((N.raw_mem a b).mp h))

theorem rank_cofinal (e : ℕ≃N.RankSet) (b a : ℕ)
    (h : (N.code e).LTread a ((N.code e).rank b)) :
    ∃ x,(N.code e).R x b ∧ (N.code e).LEread a ((N.code e).rank x) := by
  have h' := (N.code_lt e _ _).mp h
  change (e a).val<(e (N.rankAddress e b)).val at h'
  rw [N.rankAddress_read] at h'
  obtain ⟨x,hx,le⟩ := HCUniverse.rank_cofinal (N.value b) (e a).val h'
  obtain ⟨i,rfl⟩ := N.down b x hx
  refine ⟨i,(N.raw_mem i b).mpr hx,(N.code_le e _ _).mpr ?_⟩
  simpa only [code,rankAddress_read] using le

end CountableActualHCPresentation
end InvariantsUniversality.GregoryFragment
