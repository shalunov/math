import IU13BNativeSectionReadTree

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F d κ T H C a x f : M.obj}

def ReadRankBranch (M : ZFCModel.{0}) (κ C a x f : M.obj) :=
  M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega → ∃ u p g,
    BitsAt M a n u ∧ BitsAt M x n p ∧ M.sub g f ∧
    M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C

private theorem product_at' (j : CorrespondingProduct M T H C) (n u p g : M.obj) :
    M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C ↔
    M.mem (M.ordered n (M.ordered p g)) T ∧ M.mem (M.ordered n (M.ordered p u)) H := by
  refine (j _).trans ⟨?_,fun h => ⟨n,p,g,u,rfl,h⟩⟩
  rintro ⟨m,q,k,v,e,ht,hh⟩
  obtain ⟨t₁,t₂⟩ := ordered_inj (M := M) e
  exact ⟨t₁.symm ▸ ht,t₂.symm ▸ hh⟩

theorem readRankBranch_iff (j : CorrespondingProduct M T H C) :
    (∃ f, ReadRankBranch M κ C a x f) ↔ ProjectionAt M κ T x ∧ ReadBranch M H a x := by
  constructor
  · rintro ⟨f,fm,h⟩
    constructor
    · refine ⟨f,fm,?_⟩
      intro n hn
      obtain ⟨u,p,g,bits,pb,gs,root⟩ := h _ hn
      exact ⟨p,g,pb.1,pb.2,gs,((product_at' j _ _ _ _).mp root).1⟩
    · intro n hn
      obtain ⟨u,p,g,bits,pb,gs,root⟩ := h _ hn
      exact ⟨u,p,bits,pb,((product_at' j _ _ _ _).mp root).2⟩
  · rintro ⟨⟨f,fm,ht⟩,hr⟩
    refine ⟨f,fm,?_⟩
    intro n hn
    obtain ⟨p,g,ps,pb,gs,h₀⟩ := ht _ hn
    obtain ⟨u,q,ub,qb,h₁⟩ := hr _ hn
    have eq : p = q := M.laws.ext _ _ fun i =>
      ⟨fun h => (qb.2 _ (ps _ h)).mpr ((pb _ (ps _ h)).mp h),
        fun h => (pb _ (qb.1 _ h)).mpr ((qb.2 _ (qb.1 _ h)).mp h)⟩
    subst q
    exact ⟨u,p,g,ub,⟨ps,pb⟩,gs,(product_at' j _ _ _ _).mpr ⟨h₀,h₁⟩⟩

/-- One actual internal tree, independent of the input real a, represents
the complement of the closed relation's Baire projection. Its witnesses
are a real coding the finite Baire section and a full ordinal rank tape. -/
theorem closed_ordinal_projection {Y R W : M.obj}
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (onto : M.Onto d F M.omega) (wf : WF M F d W) (y : Baire M Y) (cl : closed M Y R) :
    ∃ T H C, RankedTree M F d M.omegaOne T ∧ SectionReadTree M F d Y R H ∧
      CorrespondingProduct M T H C ∧ (∀ a, real M a →
      ((¬∃ b, M.mem b Y ∧ M.atPair R a b) ↔
        ∃ x f, real M x ∧ ReadRankBranch M M.omegaOne C a x f)) := by
  obtain ⟨T,tr⟩ := exists_rankedTree M F d M.omegaOne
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
    have ra := (tree_wf_projection w dm di onto wf tr xr).mp xw
    have re := (readBranch_iff_closedSectionTree rd w dm di onto xr).mpr s
    obtain ⟨f,h⟩ := (readRankBranch_iff j).mpr ⟨ra,re⟩
    exact ⟨x,f,xr,h⟩
  · rintro ⟨x,f,xr,h⟩
    obtain ⟨ra,re⟩ := (readRankBranch_iff j).mp ⟨f,h⟩
    have xw := (tree_wf_projection w dm di onto wf tr xr).mpr ra
    have s := (readBranch_iff_closedSectionTree rd w dm di onto xr).mp re
    exact (closedSectionTree_WF w dm di y cl ar s wf).mp xw

end IU13B1.NativeProjection
