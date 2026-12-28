import IU13BNativeReadTreeInclusion
import IU13BNativeWideOrdinalProjection

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
open IU13B.ModelBT.Wadge.Projective (map_image app_image)
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d κ T H C Y R : M.obj} {Y' R' : E.obj}

theorem words_check (h : words M F) : words E (e.j F) := by
  intro f
  constructor
  · intro ff
    obtain ⟨f,ff₀,rfl⟩ := (e.members _ _).mp ff
    obtain ⟨n,hn,fm⟩ := (h _).mp ff₀
    exact ⟨e.j n,e.natural ▸ (e.mem _ _).mpr hn,e.natural ▸ map_image e fm⟩
  · rintro ⟨n,hn,fm⟩
    obtain ⟨n,hn₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hn)
    obtain ⟨s,sm,rfl⟩ := inclusion_finite_map_old e hn₀ (e.natural.symm ▸ fm)
    exact (e.mem _ _).mpr ((h _).mpr ⟨n,hn₀,sm⟩)

private theorem numbering_check (m : M.Map d F M.omega) (i : M.InjOn d F)
    (o : M.Onto d F M.omega) :
    E.Map (e.j d) (e.j F) E.omega ∧ E.InjOn (e.j d) (e.j F) ∧ E.Onto (e.j d) (e.j F) E.omega := by
  refine ⟨e.natural ▸ map_image e m,?_,?_⟩
  · intro a b ha hb q
    obtain ⟨a,ha₀,rfl⟩ := (e.members _ _).mp ha
    obtain ⟨b,hb₀,rfl⟩ := (e.members _ _).mp hb
    rw [app_image e m ha₀,app_image e m hb₀] at q
    exact congrArg e.j (i _ _ ha₀ hb₀ (e.inj _ _ q))
  · intro a ha
    obtain ⟨a,ha₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ ha)
    obtain ⟨s,hs,q⟩ := o a ha₀
    exact ⟨e.j s,(e.mem _ _).mpr hs,(app_image e m hs).trans (congrArg e.j q)⟩

/-- The same ordinal-branch tree interpreted in E, on all new E reals.
The exact residual cross-model input is agreement about extendibility
of each old finite prefix of the closed certificate, not the desired
rank-tree projection or determinacy. -/
theorem lifted_ordinal_projection (w : words M F) (m : M.Map d F M.omega)
    (i : M.InjOn d F) (o : M.Onto d F M.omega)
    (t : RankedTree M F d κ T) (h : SectionReadTree M F d Y R H)
    (j : CorrespondingProduct M T H C) (s : SupportAgreement e Y R Y' R')
    (baire : Baire E Y') (cl : closed E Y' R') (bound : E.sub E.omegaOne (e.j κ))
    {a : E.obj} (ar : real E a) :
    (¬∃ b, E.mem b Y' ∧ E.atPair R' a b) ↔
      ∃ x f, real E x ∧ ReadRankBranch E (e.j κ) (e.j C) a x f := by
  have t' := rankedTree_check e t
  have h' := sectionReadTree_check e s h
  have j' := correspondingProduct_check e t h j
  have w' := words_check e w
  obtain ⟨m',i',o'⟩ := numbering_check e m i o
  obtain ⟨W,wf⟩ := tree_set E (e.j F) (e.j d)
  constructor
  · intro nb
    obtain ⟨x,xs⟩ := exists_closedSectionTree E (e.j F) (e.j d) Y' R' a
    have xr : real E x := (E.laws.power_spec _ _).mpr (fun i h => ((xs i).mp h).1)
    have xw := (closedSectionTree_WF w' m' i' baire cl ar xs wf).mpr nb
    have ra := (tree_wf_projection_wide w' m' i' o' wf t' xr bound).mp xw
    have re := (readBranch_iff_closedSectionTree h' w' m' i' o' xr).mpr xs
    obtain ⟨f,h⟩ := (readRankBranch_iff j').mpr ⟨ra,re⟩
    exact ⟨x,f,xr,h⟩
  · rintro ⟨x,f,xr,branch⟩
    obtain ⟨ra,re⟩ := (readRankBranch_iff j').mp ⟨f,branch⟩
    have xw := (tree_wf_projection_wide w' m' i' o' wf t' xr bound).mpr ra
    have xs := (readBranch_iff_closedSectionTree h' w' m' i' o' xr).mp re
    exact (closedSectionTree_WF w' m' i' baire cl ar xs wf).mp xw

end IU13B1.NativeProjection
