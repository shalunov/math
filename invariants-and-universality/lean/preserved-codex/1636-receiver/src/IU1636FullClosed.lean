import IU1635Iteration

/-! The projection needed in §16.3.6: closure of the signed dense data
in the preparation gives short decision on the full order. -/
noncomputable section
namespace IU.Model1636
open Cardinal Order EastonGround DeltaCount
open scoped Classical

variable {θ ν : Cardinal.{0}} {g : IU1635.Gates θ ν}

theorem live_move {p q : IU1635.Prep θ ν} {d : IU1635.Data θ ν}
    (h : g.Legal p d) (hle : q ≤ p) : g.Legal q d := by
  intro i a ha
  exact ⟨(g.one i a).lower (show (q,IU1635.cut i d) ≤ (p,IU1635.cut i d)
    from ⟨hle,le_rfl⟩) (h i a ha).1,
    fun b hb => (g.two i a b).lower (show (q,IU1635.cut i d) ≤ (p,IU1635.cut i d)
    from ⟨hle,le_rfl⟩) ((h i a ha).2 b hb)⟩

theorem realize_live {p : IU1635.Prep θ ν} {d : IU1635.Data θ ν}
    (h : condition p ≤ g.live d) :
    ∃ q ≤ p, g.Legal q d := by
  obtain ⟨q,hq,r,hr⟩ := condition_choose h
  have ha : q ∈ roSet (condition r.val) := (condition_le_iff _ _).mp hr
  obtain ⟨s,hs,hsr⟩ := (lower_mem_double _ _).mp ha q le_rfl
  exact ⟨s,hs.trans hq,live_move r.property hsr⟩

theorem full_closed (hν : ν.IsRegular) (h : g.Closed) :
    SparseSpectrum.ClosedBelow ν g.Full := by
  intro o ho a ha
  let d (i) := (a i).val.2
  let p (i) := (a i).val.1
  obtain ⟨q,hq⟩ := LockedRows.coherent_rows_closed_short hν o ho p
    (fun _ _ e => (ha e).1)
  let names (i) : IU1632.Index (PosetRO (IU1635.Prep θ ν)) (IU1635.Data θ ν) :=
    ⟨fun z => if z = d i then ⊤ else ⊥,
      top_unique (le_iSup_of_le (d i) (ite_eq_left rfl).ge),by
        intro a b h
        by_cases ha : a = d i
        · rw [ite_eq_right (show b ≠ d i from fun hb => h (ha.trans hb.symm))]
          exact disjoint_bot_right
        · rw [ite_eq_right ha]
          exact disjoint_bot_left⟩
  have hm (i w) : w ≠ d i → (names i).piece w = ⊥ := fun e => ite_eq_right e
  have hl (i w) : condition q ⊓ (names i).piece w ≤ g.live w := by
    by_cases e : w = d i
    · subst w
      exact inf_le_left.trans (le_iSup_of_le
        (⟨q, live_move (a i).property.2 (hq i)⟩ : {z // g.Legal z (d i)}) le_rfl)
    · rw [hm i w e,inf_bot_eq]
      exact bot_le
  have hd (i j) (hij : i ≤ j) (x y) :
      condition q ⊓ (names i).piece x ⊓ (names j).piece y ≠ ⊥ → y ≤ x := by
    intro hne
    have hx : x = d i := by
      by_contra e
      exact hne (by rw [hm i x e,inf_bot_eq,bot_inf_eq])
    have hy : y = d j := by
      by_contra e
      exact hne (by rw [hm j y e,inf_bot_eq])
    rw [hx,hy]
    exact (ha hij).2
  obtain ⟨r,hr,w,hw⟩ := condition_choose (h o ho names (condition q) hl hd)
  obtain ⟨s,hs,hlegal⟩ := realize_live (hw.trans inf_le_left)
  refine ⟨⟨(s,w),fun _ _ => Set.mem_univ _,hlegal⟩,fun i => ⟨hs.trans (hr.trans (hq i)),?_⟩⟩
  have hb : condition r ≤ ⨆ z : {v : IU1635.Data θ ν // w ≤ v}, (names i).piece z.val :=
    hw.trans (inf_le_right.trans (iInf_le _ i))
  obtain ⟨t,_,z,hz⟩ := condition_choose hb
  have he : z.val = d i := by
    by_contra e
    exact roSet_bot t ((condition_le_iff _ _).mp (hz.trans_eq (hm i z.val e)))
  exact z.property.trans_eq he

#print axioms full_closed
end IU.Model1636
