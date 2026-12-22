module
public import StrictOrdinaryNullBase16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16
variable {n d e:ℕ}{X:Set (Vec n)}{W:Set (Point n)}{L:Layout W d}
theorem Catalogue.patch_in_regular (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Chamber C.walls)
    (j:↥L.jets)(pos:0<C.mass i.val j.val)(A:Rows 2 n)(plane:j.val.range=(realRows A).ker):
    j.val '' patch C.walls i.val⊆RegularFlat W A:=by
  let p:=realRows L.frame
  have pj:∀y,p (j.val y)=y:=L.onto _ j.property
  let patch':=patch C.walls i.val
  have op:IsOpen patch':=by rw [show patch'=strictChamber ⊤ (signed i.val) from patch_signed _]
                            have eq:strictChamber ⊤ (signed i.val)=⋂a,{x|signed i.val a x<0}:=by ext x;simp [strictChamber]
                            rw [eq];exact isOpen_iInter_of_finite (fun a=>isOpen_lt (signed i.val a).continuous continuous_const)
  have inner:j.val '' patch' ⊆RegularFlat W A:=by
    rintro _ ⟨y,yin,rfl⟩
    have tr:=C.carrier_subset M ih _ _ j.property pos
    have yt:j.val y∈Trop W:=tr ⟨_,subset_closure yin,rfl⟩
    have near:∀ᶠv in 𝓝 (j.val y), p v∈patch':=p.continuous_of_finiteDimensional.continuousAt.tendsto.eventually (op.mem_nhds (by simpa only [pj] using yin))
    have sep:∀j':↥L.jets,j'≠j→∀ᶠv in 𝓝 (j.val y),j'.val (p v)≠v:=by
      intro j' ne
      have diff:j'.val y≠j.val y:=fun eq=>ne (Subtype.ext (C.separates y yin.1 j'.property j.property eq))
      apply ((isOpen_ne_fun (j'.val.continuous_of_finiteDimensional.comp p.continuous_of_finiteDimensional) continuous_id).mem_nhds)
      change j'.val (p (j.val y))≠j.val y;rw [pj];exact diff
    have guard:∀ᶠv in 𝓝 (j.val y),∀j':↥L.jets,j'≠j→j'.val (p v)≠v:=
      eventually_all.mpr (fun k=>by
        by_cases eq:k=j
        · exact Eventually.of_forall (fun _ ne=>(ne eq).elim)
        exact (sep k eq).mono fun v hv _=>hv)
    refine ⟨yt,?_⟩;filter_upwards [near,guard] with w reg excl
    constructor
    · intro wt
      obtain ⟨f,ff,fw⟩:=L.covers w wt
      have same:(⟨f,ff⟩:↥L.jets)=j:=by by_contra ne;exact excl _ ne fw
      have eq:f=j.val:=congrArg Subtype.val same
      have rw:w∈(realRows A).ker:=plane ▸ (show w∈j.val.range from ⟨p w,eq ▸ fw⟩)
      exact fun i=>(realRows_coord A w i).symm.trans (congrFun rw i)
    intro van
    have wker:w∈(realRows A).ker:=funext (fun i=>(realRows_coord A w i).trans (van i))
    obtain ⟨y',rfl⟩:w∈j.val.range:=plane.symm ▸ wker
    exact tr ⟨y',subset_closure (pj y' ▸ reg),rfl⟩
  exact inner

theorem Catalogue.patch_regular (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Chamber C.walls)
    (j:↥L.jets)(pos:0<C.mass i.val j.val)(A:Rows 2 n)(plane:j.val.range=(realRows A).ker):
    j.val '' closure (patch C.walls i.val)⊆closure (RegularFlat W A):=by
  rintro _ ⟨y,h,rfl⟩
  exact (closure_mono (C.patch_in_regular M ih i j pos A plane))
    (mem_closure_image j.val.continuous_of_finiteDimensional.continuousAt h)

theorem Catalogue.cell_null_contact (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ)
    (hx:ClosedPrime X) (dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)
    (no:¬OrdinarySheet W X)(A:Rows 2 n)(hi:Indep A)(plane:i.val.2.val.range=(realRows A).ker)
    (dom:Dominant X (addMap A)):
    volume (closure {v|∃x∈X,addMap A x=imaginaryBase v ∧ realVector x∈(C.bank i).carrier})=0:=by
  apply measure_mono_null _ (null_contact hx dim conic M.closed M.irred no A hi dom)
  apply closure_mono;rintro v ⟨x,xm,eq,reg⟩
  exact ⟨x,xm,eq,C.patch_regular M ih i.val.1 i.val.2 i.property A plane (C.bank_carrier i ▸ reg)⟩
end EAC.ResultI.StrictCone.Newton16
end
