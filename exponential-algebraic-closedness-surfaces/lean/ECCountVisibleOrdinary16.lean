module
public import ECCountDominantInitial16
public import ECCountVisibleDisplacement16
public import StrictCoefficientDilation16
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Normal14 Ordinary16 Toric16.General16 Phase15 Count.HP
variable {n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
theorem Catalogue.zero_bank (C:Catalogue L)(i:Occupied C.occ):0∈(C.bank i).carrier:=by
  rw [C.bank_carrier];refine ⟨0,?_,map_zero _⟩
  obtain ⟨v,hv⟩:=i.val.1.2
  apply mem_closure_of_tendsto (f:=fun t:ℝ=>t • v) (b:=𝓝[>] (0:ℝ)) (by simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).smul_const v)
  filter_upwards [self_mem_nhdsWithin] with t (tp:0<t)
  exact (patch_dilate _ _ tp _).mpr hv

theorem Catalogue.visible_zero (C:Catalogue L)(M:Model W e)(ih:Fin d)(N:Space n→L[ℝ]Space d)
    (active:(interior (N '' Trop W)).Nonempty):0∈retained C.bank N:=by
  classical
  let p(j:↥L.jets):Space d→ₗ[ℝ]Space d:=N.toLinearMap.comp j.val
  let cuts(j:↥L.jets):Set (Space d):=if Function.Surjective (p j) then (p j) '' (j.val ⁻¹' Trop W) else (p j).range
  have closed(j:↥L.jets):IsClosed (cuts j):=by
    dsimp only [cuts];split_ifs with sur
    · let eq:=LinearEquiv.ofBijective (p j) ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
      exact eq.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ ((closed_trop W).preimage j.val.continuous_of_finiteDimensional)
    exact (p j).range.closed_of_finiteDimensional
  have sub:N '' Trop W⊆⋃j,cuts j:=by
    rintro _ ⟨w,hw,rfl⟩;obtain ⟨j,jf,eq⟩:=L.covers _ hw
    refine mem_iUnion.mpr ⟨⟨j,jf⟩,?_⟩
    dsimp only [cuts];split_ifs
    · exact ⟨realRows L.frame w,by change j (realRows L.frame w)∈Trop W; rwa [eq],congrArg N eq⟩
    exact ⟨realRows L.frame w,congrArg N eq⟩
  obtain ⟨j,live⟩:=detect_piece cuts closed sub active
  have sur:Function.Surjective (p j):=by
    by_contra ns;rw [show cuts j=((p j).range:Set _) from ite_eq_right ns] at live
    exact ns (LinearMap.range_eq_top.mp ((p j).range.eq_top_of_nonempty_interior' live))
  have inj:Function.Injective (p j):=LinearMap.injective_iff_surjective.mpr sur
  let U:= (p j) ⁻¹' interior (cuts j)
  have op:IsOpen U:=isOpen_interior.preimage (p j).continuous_of_finiteDimensional
  obtain ⟨y,hy⟩:=live;obtain ⟨x,ex⟩:=sur y
  have xU:x∈U:=by change p j x∈interior (cuts j);rwa [ex]
  obtain ⟨oc,den⟩:=regular_open_dense C.walls C.reduced
  have denses:=den.inter_of_isOpen_left (dense_genericRates d) oc
  obtain ⟨v,⟨reg,gen⟩,vU⟩:=((mem_closure_iff_frequently.mp (denses x)).and_eventually (op.mem_nhds xU)).exists
  have cv:p j v∈cuts j:=interior_subset vU
  rw [show cuts j=(p j) '' (j.val ⁻¹' Trop W) from ite_eq_left sur] at cv
  obtain ⟨u,hu,ue⟩:=cv
  have vt:j.val v∈Trop W:=inj ue ▸ hu
  obtain ⟨a,matcha⟩:=matching_exists M L.pos ih L.h L.C L.cp L.proper v gen
  have us:=universal_support M L.pos ih L.h L.C L.cp L.proper v gen a matcha
  obtain ⟨l,al⟩:j.val v∈range a:=us ▸ ⟨vt,L.onto _ j.2 v⟩
  have pos:0<C.mass (label C.walls v) j.val:=by
    rw [C.counts v reg a matcha _ j.2];exact Finset.card_pos.mpr ⟨l,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using al⟩
  let i:Occupied C.occ:=⟨(⟨label C.walls v,⟨v,reg,rfl⟩⟩,j),pos⟩
  refine ⟨i,?_,C.zero_bank i⟩
  rintro w ⟨v,_,rfl⟩ hv
  have pv:p j v=0:=hv
  exact (show v=0 from inj (pv.trans (p j).map_zero.symm)) ▸ map_zero _
end EAC.ResultI.StrictCone.Newton16
end

