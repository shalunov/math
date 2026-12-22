module
public import TropicalActualFan15
public import StrictTropicalPatch15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns
variable {n k d:ℕ}
def chamberPlane (A:Rows k n) (w:WeightCone n) : Submodule ℝ (WeightCone n) :=
  ⨅ i:{i:Fin k // wt (A i) w=0},(realRows (fun _:Fin 1=>A i.val)).ker

theorem chamber_mem {A:Rows k n} {w x:WeightCone n}:x∈chamberPlane A w ↔
    ∀i,wt (A i) w=0 → wt (A i) x=0 := by
  simp only [chamberPlane,Submodule.mem_iInf]
  constructor
  · intro mem i zi;exact (realRows_coord (fun _:Fin 1=>A i) x 0).symm.trans (congrFun (mem ⟨i,zi⟩) 0)
  · intro hz i;funext j;exact (realRows_coord _ _ _).trans (hz i i.2)

theorem chamber_patch (A:Rows k n) (w:WeightCone n):
    ∀ᶠ x in 𝓝 w,x∈chamberPlane A w → ∀i,sgn3 (wt (A i) w)=sgn3 (wt (A i) x) := by
  have one (i:Fin k):∀ᶠ x in 𝓝 w, x∈chamberPlane A w → sgn3 (wt (A i) w)=sgn3 (wt (A i) x) := by
    have C:Continuous (wt (A i)):=by unfold wt;fun_prop
    rcases lt_trichotomy (wt (A i) w) 0 with neg|zero|pos
    · filter_upwards [C.continuousAt.eventually_lt_const neg] with x hx _
      simp [sgn3,neg,hx]
    · exact Eventually.of_forall fun x hx=>by rw [chamber_mem.mp hx i zero,zero]
    · filter_upwards [C.continuousAt.eventually_const_lt pos] with x hx _
      simp [sgn3,not_lt.mpr pos.le,not_lt.mpr hx.le,pos.ne',hx.ne']
  filter_upwards [eventually_all.mpr one] with x all hx i
  exact all i hx

/-- Every nonempty sign chamber of the literal fan is bounded in dimension
by the true toric dimension. A chamber attaining the bound gives an actual
regular top flat with exactly its span, rather than only hypothetical normals. -/
theorem chamber_top {W:Set (Point (d+2))} (dim:¬AtLeast W Prod.snd (d+1))
    (A:Rows k (d+2)) (w:WeightCone (d+2)) (hw:w∈Trop W)
    (test:∀x,(∀i,sgn3 (wt (A i) w)=sgn3 (wt (A i) x))→x∈Trop W) :
    finrank ℝ (chamberPlane A w)≤d ∧ (d≤finrank ℝ (chamberPlane A w) →
    ∃B:Rows 2 (d+2),Indep B ∧ (RegularFlat W B).Nonempty ∧ (realRows B).ker=chamberPlane A w) := by
  classical
  let H:=chamberPlane A w
  have wm:w∈H:=chamber_mem.mpr (fun _ h=>h)
  let c:H:=⟨w,wm⟩
  have patch:∀ᶠ (x:H) in 𝓝 c,(x:WeightCone (d+2))∈Trop W := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (chamber_patch A w)] with x hx
    exact test x (hx x.2)
  obtain ⟨U,sub,op,inside⟩:=mem_nhds_iff.mp patch
  obtain ⟨M,ind,cover⟩:=tropical_flat_cover dim
  let bad:={i:↥M // ¬ H ≤ (realRows i.val).ker}
  let plane (i:bad):=((realRows i.val.val).ker).comap H.subtype
  have dense (i:bad):Dense ((plane i:Set H)ᶜ):=by
    rw [← interior_eq_empty_iff_dense_compl]
    refine not_nonempty_iff_eq_empty.mp fun hn=>i.2 ?_
    have full:plane i=⊤:=(plane i).eq_top_of_nonempty_interior' hn
    intro x hx;exact (show (⟨x,hx⟩:H)∈plane i from full ▸ Submodule.mem_top)
  have many:Dense (⋂i:bad,(plane i:Set H)ᶜ):=
    dense_iInter_of_isOpen (fun i=>(plane i).closed_of_finiteDimensional.isOpen_compl) dense
  obtain ⟨x,inU,skip⟩:=many.inter_open_nonempty U op ⟨c,inside⟩
  obtain ⟨B,bm,eq⟩:=cover x (sub inU)
  have hsub:H≤(realRows B).ker:=by
    by_contra no
    apply mem_iInter.mp skip ⟨⟨B,bm⟩,no⟩
    apply funext;intro i;exact (realRows_coord ..).trans (eq i)
  have hdim:=ker_dimension B (ind _ bm)
  have cap:finrank ℝ H≤d:=(Submodule.finrank_mono hsub).trans hdim.le
  refine ⟨cap,?_⟩
  intro lower
  have rank:finrank ℝ H=d:=le_antisymm cap lower
  let e:(Fin d→ℝ)≃ₗ[ℝ]H:=LinearEquiv.ofFinrankEq _ _ (by simp [rank])
  let L:=H.subtype.comp e.toLinearMap
  have inj:Function.Injective L:=Subtype.val_injective.comp e.injective
  let Z: Set (Fin d→ℝ):=e⁻¹' U
  obtain ⟨D,di,active,same⟩:=top_flat_of_patch dim L inj Z (op.preimage e.toContinuousLinearEquiv.continuous)
    ⟨e.symm c,by simpa [Z] using inside⟩ (fun v hv=>sub hv)
  exact ⟨D,di,active,same.trans (by dsimp only [L];rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr e.surjective,Submodule.map_top,Submodule.range_subtype])⟩

end EAC.ResultI.StrictCone
end
