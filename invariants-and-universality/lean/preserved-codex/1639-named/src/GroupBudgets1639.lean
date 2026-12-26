import GroupSets1639

/-! The W-name size comparison and the indexed presentation give
exactly the same budgets, including zero. Their witnesses can be
realized on the original condition, without first making it smaller. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing EastonBV EastonBV.Name IU1631 IU1632
namespace IU1639.NamedGroup
universe u
variable {κ μ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {p q : B} {V M H : Name B} {t : Bool}

theorem Wmake (hk : ℵ₀ ≤ κ) (hp : ⊥ < p) (h : Family t p κ (readLaws V) μ) :
    ∃ M : Name B, p ≤ WcoversGroups t κ V μ M := by
  have hpos := pos_budget hk hp h
  obtain ⟨J,L,hJ,hg,hi,hc⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(Slot μ) = #J from (mk_ord_toType μ).trans hJ.symm)
  let g (j : Slot μ) := storeGroup (L (e j))
  have hJ' : Nonempty (Slot μ) := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact Cardinal.one_le_iff_ne_zero.mp hpos)
  obtain ⟨j₀⟩ := hJ'
  refine ⟨namedFamilyValues g,le_inf (le_inf (le_top.trans (range_small g j₀).ge)
    (le_iInf fun H => over fun r hr hm => ?_))
    (le_iInf fun D => le_iInf fun G => over fun r hr ha => ?_)⟩
  · rw [range_mem] at hm
    exact split_join hm fun j _ hs hj => le_iSup_of_le (L (e j)) (le_inf hj
      ((hs.trans hr).trans (host_iff.mpr ⟨hg _,fun h' => hi h' _⟩)))
  · have ha' := (le_inf hr ha).trans (covers_names.mp hc D G)
    refine split_join ha' fun j _ _ hj => le_iSup_of_le (storeGroup (L j)) (le_inf ?_ ?_)
    · rw [range_mem]
      refine le_iSup_of_le (e.symm j) ?_
      unfold g
      rw [e.apply_symm_apply,beq_refl]
      exact le_top
    rw [read_store]
    exact hj

theorem Wlists (h : p ≤ WfamilyGroups t κ V μ) :
    Family t p κ (readLaws V) μ := by
  have : Nonempty (Name B) := ⟨V⟩
  obtain ⟨I,d,G,hG⟩ := Raw.choosePieces (WcoversGroups t κ V μ) h
  have pick (i : I) :
      ∃ L : Slot μ → Table κ B, (∀ j, p ⊓ d.piece i ≤ hostTest t (readLaws V) (L j)) ∧
        Covers (p ⊓ d.piece i) κ (readLaws V) L := by
    by_cases he : p ⊓ d.piece i = ⊥
    · rw [he]
      exact ⟨fun _ => (fun _ => ⊥,fun _ => ⊥),fun _ => bot_le,fun _ =>
        inf_le_left.trans bot_le⟩
    exact Wextract (bot_lt_iff_ne_bot.mpr he) (hG i)
  choose L ht hc using pick
  choose H hH using fun j => Abelian.mix_table d (fun i => L i j)
  have hh (j : Slot μ) : p ≤ hostTest t (readLaws V) (H j) := by
    refine split_join (le_top.trans d.total.ge) fun i r hr hi => ?_
    have hm := (le_inf hr hi).trans (ht i j)
    cases t
    · exact (hH j i).group.le hi hm
    · exact ((hH j i).model _).le hi hm
  refine ⟨Slot μ,H,mk_ord_toType μ,fun j => (host_iff.mp (hh j)).1,
    fun e j => (host_iff.mp (hh j)).2 e,fun A => ?_⟩
  refine split_join (le_top.trans d.total.ge) fun i r hr hi => ?_
  have he := (le_inf (le_inf (hr.trans inf_le_left) hi) (hr.trans inf_le_right)).trans (hc i A)
  exact split_join he fun j _ hs hj => le_iSup_of_le j (split_join hj fun F _ hu hf =>
    le_iSup_of_le F (((hH j i).target A F).le ((hu.trans hs).trans hi) hf))

theorem Wfamily_iff (hk : ℵ₀ ≤ κ) :
    p ≤ WfamilyGroups t κ V μ ↔ Family t p κ (readLaws V) μ := by
  refine ⟨Wlists,fun h => ?_⟩
  by_cases he : p = ⊥
  · exact he.le.trans bot_le
  obtain ⟨M,hM⟩ := Wmake hk (bot_lt_iff_ne_bot.mpr he) h
  exact le_iSup_of_le M hM

theorem Wnumber_eq (hk : ℵ₀ ≤ κ) :
    sInf {μ | p ≤ WfamilyGroups t κ V μ} = number t p κ (readLaws V) :=
  congrArg sInf (Set.ext fun _ => Wfamily_iff hk)

theorem Wminimum (hk : ℵ₀ ≤ κ) (hp : ⊥ < p)
    (h : IsLeast {q | Family t p κ (readLaws V) q} μ) :
    IsLeast {q | p ≤ WfamilyGroups t κ V q} μ ∧
    ∃ M : Name B, p ≤ WcoversGroups t κ V μ M := by
  refine ⟨?_,Wmake hk hp h.1⟩
  rw [show {q | p ≤ WfamilyGroups t κ V q} =
    {q | Family t p κ (readLaws V) q} from Set.ext fun _ => Wfamily_iff hk]
  exact h

end IU1639.NamedGroup
