import IU13BNativeClosedOrdinalProjection

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
open IU13B1.Projection

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F d κ T W x : M.obj}

theorem falling_widen {α f : M.obj} (h : Falling M F d x α f) (b : M.sub α κ) :
    Falling M F d x κ f :=
  ⟨⟨h.1.1,fun s hs => ⟨b _ (h.1.2 s hs).1,(h.1.2 s hs).2⟩⟩,h.2⟩

theorem rankTape_iff_wide (w : words M F) (dm : M.Map d F M.omega)
    (di : M.InjOn d F) (onto : M.Onto d F M.omega)
    (wf : WF M F d W) (xr : real M x) (bound : M.sub M.omegaOne κ) :
    M.mem x W ↔ valid M F d x ∧ ∃ f, RankTape M F d x κ f := by
  constructor
  · intro m
    obtain ⟨_,h⟩ := ordinals w dm di wf m
    exact ⟨((wf _).mp m).2.1,rankTape_of_falling dm di onto (falling_widen h bound)⟩
  · rintro ⟨v,_,t⟩
    obtain ⟨_,h⟩ := falling_of_rankTape dm t
    exact (wf _).mpr ⟨xr,v,h.no_branch w⟩

theorem tree_wf_projection_wide {W T : M.obj} (w : words M F)
    (dmap : M.Map d F M.omega) (dinj : M.InjOn d F) (donto : M.Onto d F M.omega)
    (wf : WF M F d W) (treeCode : RankedTree M F d κ T) (hx : real M x) (bound : M.sub M.omegaOne κ) :
    M.mem x W ↔ ProjectionAt M κ T x := by
  rw [rankTape_iff_wide w dmap dinj donto wf hx bound]
  constructor
  · rintro ⟨v,f,fm,ff⟩
    refine ⟨f,fm,?_⟩
    intro n hn
    obtain ⟨p,hp⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    have sub : M.sub p n := fun i h => ((hp i).mp h).1
    have bit (i) (hi : M.mem i n) : M.mem i p ↔ M.mem i x :=
      (hp i).trans (and_iff_right hi)
    obtain ⟨g,⟨gm,gw⟩,gs⟩ := ff n hn
    refine ⟨p,g,sub,bit,gs,(rankedTree_at treeCode).mpr ⟨hn,sub,?_,gm,?_⟩⟩
    · intro s t i j hs ht st di dj hi hj h
      exact (bit _ hi).mpr (v _ _ _ _ hs ht st di dj ((bit _ hj).mp h))
    · intro s t i j hs ht di dj hi hj bi bj st
      exact gw _ _ _ _ hs ht di dj hi hj ((bit _ hi).mp bi) ((bit _ hj).mp bj) st
  · rintro ⟨f,fm,ff⟩
    refine ⟨?_,f,fm,?_⟩
    · intro s t i j hs ht st di dj bj
      have hi := (pair_domain dmap di).2
      have hj := (pair_domain dmap dj).2
      have bounded : ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem j n := by
        rcases M.omega_ord.2.2 _ _ hi hj with e|e|e
        · exact ⟨M.succ i,M.laws.infinity.1.2 _ hi,(M.mem_succ _ _).mpr (.inr rfl),
            (M.mem_succ _ _).mpr (.inr e.symm)⟩
        · exact ⟨M.succ j,M.laws.infinity.1.2 _ hj,(M.mem_succ _ _).mpr (.inl e),
            (M.mem_succ _ _).mpr (.inr rfl)⟩
        · exact ⟨M.succ i,M.laws.infinity.1.2 _ hi,(M.mem_succ _ _).mpr (.inr rfl),
            (M.mem_succ _ _).mpr (.inl e)⟩
      obtain ⟨n,hn,ni,nj⟩ := bounded
      obtain ⟨p,g,_,bit,_,tree⟩ := ff _ hn
      exact (bit _ ni).mp (((rankedTree_at treeCode).mp tree).2.2.1 _ _ _ _ hs ht st di dj
        ni nj ((bit _ nj).mpr bj))
    · intro n hn
      obtain ⟨p,g,_,bit,gs,tree⟩ := ff _ hn
      obtain ⟨_,_,_,gm,gw⟩ := (rankedTree_at treeCode).mp tree
      refine ⟨g,⟨gm,?_⟩,gs⟩
      intro s t i j hs ht di dj hi hj bi bj st
      exact gw _ _ _ _ hs ht di dj hi hj ((bit _ hi).mpr bi) ((bit _ hj).mpr bj) st

/-- One actual internal tree, independent of the input real a, represents
the complement of the closed relation's Baire projection. Its witnesses
are a real coding the finite Baire section and a full ordinal rank tape. -/
theorem closed_ordinal_projection_wide {Y R W : M.obj}
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (onto : M.Onto d F M.omega) (wf : WF M F d W) (y : Baire M Y) (cl : closed M Y R)
    (bound : M.sub M.omegaOne κ) :
    ∃ T H C, RankedTree M F d κ T ∧ SectionReadTree M F d Y R H ∧
      CorrespondingProduct M T H C ∧ (∀ a, real M a →
      ((¬∃ b, M.mem b Y ∧ M.atPair R a b) ↔
        ∃ x f, real M x ∧ ReadRankBranch M κ C a x f)) := by
  obtain ⟨T,tr⟩ := exists_rankedTree M F d κ
  obtain ⟨H,rd⟩ := exists_sectionReadTree M F d Y R
  obtain ⟨C,j⟩ := exists_correspondingProduct M T H
  refine ⟨T,H,C,tr,rd,j,?_⟩
  intro a ar
  constructor
  · intro nb
    obtain ⟨x,s⟩ := exists_closedSectionTree M F d Y R a
    have xr : real M x :=
      (M.laws.power_spec _ _).mpr (fun i h => ((s i).mp h).1)
    have xw := (closedSectionTree_WF w dm di y cl ar s wf).mpr nb
    have ra := (tree_wf_projection_wide w dm di onto wf tr xr bound).mp xw
    have re := (readBranch_iff_closedSectionTree rd w dm di onto xr).mpr s
    obtain ⟨f,h⟩ := (readRankBranch_iff j).mpr ⟨ra,re⟩
    exact ⟨x,f,xr,h⟩
  · rintro ⟨x,f,xr,h⟩
    obtain ⟨ra,re⟩ := (readRankBranch_iff j).mp ⟨f,h⟩
    have xw := (tree_wf_projection_wide w dm di onto wf tr xr bound).mpr ra
    have s := (readBranch_iff_closedSectionTree rd w dm di onto xr).mp re
    exact (closedSectionTree_WF w dm di y cl ar s wf).mp xw

end IU13B1.NativeProjection
