module
public import StrictResidueNormalize16
public import TropicalChamber15
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Star16
open Count.HP.Uniform.SurfaceSigns
variable {n d:ℕ} {W Y:Set (Point n)}

/-- The entire residual tangent plane lifts (together with the divisor order)
to an open patch of the true tropicalization. No lattice rank is lost in
successive degeneration, even when individual convergence rates vary. -/
theorem lifted_patch (wc:ClosedG W) (wi:Irred W) (a:WeightCone n)
    (F:Submodule ℝ (WeightCone n)) (U:Set F) (op:IsOpen U) (non:U.Nonempty)
    (star:∀x∈U,∀ᶠ t:ℝ in atTop,t•a+(x:WeightCone n)∈Trop W):
    ∃O:Set ↥((ℝ ∙ a)⊔F),IsOpen O ∧ O.Nonempty ∧ ∀x∈O,(x:WeightCone n)∈Trop W:=by
  classical
  obtain ⟨k,A,test⟩:=actual_trop_fan wc wi
  let H (i:Fin k):=((realRows (fun _:Fin 1=>A i)).ker).comap F.subtype
  let I:Type:={i:Fin k // H i≠⊤}
  letI:Fintype I:=Fintype.ofFinite _
  have dense:Dense (⋂i:I, ((H i.val:Set F)ᶜ)):=dense_iInter_of_isOpen (fun i=>(H i.val).closed_of_finiteDimensional.isOpen_compl)
    (fun i=>by rw [←interior_eq_empty_iff_dense_compl];exact not_nonempty_iff_eq_empty.mp (fun h=>i.2 ((H i.val).eq_top_of_nonempty_interior' h)))
  obtain ⟨x,xu,skip⟩:=dense.inter_open_nonempty U op non
  have zeros (i) (eq:wt (A i) x.val=0):∀v∈F,wt (A i) v=0:=by
    have f:H i=⊤:=by
      by_contra bad
      apply mem_iInter.mp skip ⟨i,bad⟩
      exact funext fun j=>(realRows_coord _ x.val j).trans eq
    intro v hv
    have mem:(⟨v,hv⟩:F)∈H i:=f ▸ Submodule.mem_top
    exact (realRows_coord (fun _:Fin 1=>A i) v 0).symm.trans (congrFun mem 0)
  have avoid (i):∀ᶠ t:ℝ in atTop,wt (A i) a≠0→wt (A i) (t•a+x.val)≠0:=by
    by_cases z:wt (A i) a=0
    · exact Eventually.of_forall (fun _ h=>(h z).elim)
    filter_upwards [eventually_gt_atTop (-wt (A i) x.val/wt (A i) a)] with t gt h
    rw [aff];intro e
    apply gt.ne'
    apply (eq_div_iff z).mpr;linarith
  obtain ⟨t,tw,ok⟩:=((star x xu).and (eventually_all.mpr avoid)).exists
  let p:=t•a+x.val
  have dec (i) (eq:wt (A i) p=0):wt (A i) a=0 ∧ wt (A i) x.val=0:=by
    have aa:wt (A i) a=0:=by by_contra ne;exact ok i ne eq
    exact ⟨aa,by simpa [p,aff,aa] using eq⟩
  let L:=(ℝ ∙ a)⊔F
  have incl:L≤chamberPlane A p:=by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro v (rfl: v=a)
      exact chamber_mem.mpr fun i eq=>(dec i eq).1
    intro v hv
    exact chamber_mem.mpr fun i eq=>zeros i (dec i eq).2 v hv
  have live:p∈L:=Submodule.add_mem _ (Submodule.mem_sup_left ((ℝ ∙ a).smul_mem t (Submodule.mem_span_singleton_self a))) (Submodule.mem_sup_right x.property)
  have germ:∀ᶠ z:L in 𝓝 ⟨p,live⟩,(z.val:WeightCone n)∈Trop W:=by
    have ct:ContinuousAt ((↑):L→WeightCone n) ⟨p,live⟩:=continuous_subtype_val.continuousAt
    filter_upwards [ct.tendsto.eventually (chamber_patch A p)] with z s
    exact (test p z.val (s (incl z.property))).mp tw
  obtain ⟨O,into,opened,here⟩:=mem_nhds_iff.mp germ
  exact ⟨O,opened,⟨_,here⟩,fun z hz=>into hz⟩

theorem lifted_flat {W:Set (Point (d+2))} (wc:ClosedG W) (wi:Irred W) (dim:¬AtLeast W Prod.snd (d+1))
    (a:WeightCone (d+2)) (F:Submodule ℝ (WeightCone (d+2))) (U:Set F) (op:IsOpen U) (non:U.Nonempty)
    (star:∀x∈U,∀ᶠ t:ℝ in atTop,t•a+(x:WeightCone (d+2))∈Trop W)
    (rank:finrank ℝ ↥((ℝ ∙ a)⊔F)=d):
    ∃A:Rows 2 (d+2),Indep A ∧ (RegularFlat W A).Nonempty ∧ (realRows A).ker=((ℝ ∙ a)⊔F):=by
  classical
  let L:=(ℝ ∙ a)⊔F
  obtain ⟨O,oo,no,inc⟩:=lifted_patch wc wi a F U op non star
  let e:(Fin d→ℝ)≃ₗ[ℝ]L:=LinearEquiv.ofFinrankEq _ _ (by simp [L,rank])
  let J:=L.subtype.comp e.toLinearMap
  have inj:Function.Injective J:=Subtype.val_injective.comp e.injective
  obtain ⟨p,po⟩:=no
  obtain ⟨A,ai,ar,flat⟩:=top_flat_of_patch dim J inj (e⁻¹' O) (oo.preimage e.toContinuousLinearEquiv.continuous) ⟨e.symm p,by simpa using po⟩ (fun v hv=>inc _ hv)
  refine ⟨A,ai,ar,?_⟩
  simpa [J,LinearMap.range_comp,LinearMap.range_eq_top.mpr e.surjective] using flat
end EAC.ResultI.StrictCone.Star16
end
