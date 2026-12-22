module
public import OrdinaryNewtonChambers16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d:ℕ}
abbrev Branch (d n:ℕ):=WeightCone d→ₗ[ℝ]WeightCone n
structure Layout (W:Set (Point n)) (d:ℕ) where
  frame:Rows d n
  pos:∀i j,0<frame i j
  h:Weighted15.RootChart (chart0 W) (plain frame)
  C:ℝ
  cp:0<C
  proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap frame p.2)‖)
  jets: Finset (Branch d n)
  onto:∀j∈jets,∀x,realRows frame (j x)=x
  covers:∀w∈Trop W,∃j∈jets,j (realRows frame w)=w
  integralPlane:∀j∈jets,∃N:Rows 2 n,Indep N ∧ j.range=(realRows N).ker

/-- Simultaneous rational top planes, one proper finite toric projection
and a single algebraic actual root presentation; even nongeneric
tropical fibres embed in the same finite list of linear branches. -/
theorem actual_layout {W:Set (Point (d+2))} (m:Model W d):Nonempty (Layout W d):=by
  obtain ⟨s,dom⟩:=m.codim.1
  obtain ⟨A,hi,⟨w,wt⟩,_⟩:=regular_flat_over m.closed m.irred s dom m.codim.2
  obtain ⟨S,hS,cover⟩:=tropical_flat_cover m.codim.2
  let L:=fun D:Rows 2 (d+2)=>(realRows D).ker
  let T:=insert (L A) (S.image L)
  have rk (K)(h:K∈T):finrank ℝ K≤d:=by
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (ker_dimension A hi).le
    obtain ⟨N,hN,rfl⟩:=Finset.mem_image.mp h;exact (ker_dimension N (hS _ hN)).le
  obtain ⟨B,pos,inj⟩:=positive_frame d T rk
  obtain ⟨z,zt,gen⟩:=projected_open A hi wt B (inj _ (Finset.mem_insert_self ..))
  have ker (x) (xt:x∈Trop W):realRows B x=0→x=0:=by
    obtain ⟨D,sd,h⟩:=cover x xt
    exact inj (L D) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨D,sd,rfl⟩)) x (funext fun i=>(realRows_coord ..).trans (h i))
  obtain ⟨C,cp,bound⟩:=log_proper m.closed B ker
  let D:=(fun a:↥S=>((realRows B).comp (L a.val).subtype))
  have one (a:↥S):Function.Injective (D a):=(injective_iff_map_eq_zero _).mpr fun v hz=>Subtype.ext
    (inj (L a.val) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.val,a.2,rfl⟩)) v.val v.2 hz)
  have full (a:↥S):Function.Surjective (D a):=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj (one _)];simpa [L] using ker_dimension a.val (hS _ a.2)))
  let E:=fun a:↥S=>LinearEquiv.ofBijective (D a) ⟨one a,full a⟩
  let G:=fun a:↥S=>(L a.val).subtype.comp (E a).symm.toLinearMap
  have back (a:↥S)(x):realRows B (G a x)=x:=(E a).apply_symm_apply x
  have image (a:↥S)(x)(hx:x∈L a.val):G a (realRows B x)=x:=congrArg Subtype.val ((E a).symm_apply_apply ⟨x,hx⟩)
  have proj:Dominant W (fun p=>monMap B p.2):=generic_dominant m.closed B zt gen
  obtain ⟨h⟩:=Weighted15.prescribed_root_chart _ (chart_prime_gen m (fun _=>false)) (fun hi=>m.codim.2 ((Toric16.FiniteAtlas.chart_lower m.closed _).mp hi)) (plain B) (by
    intro f hf hh;apply proj f hf;intro p hp;simpa only [eval_plain _ pos] using hh _ (include_chart0 hp))
  refine ⟨⟨B,pos,h,C,cp,bound,Finset.univ.image G,?_,?_,?_⟩⟩
  · rintro _ mem;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp mem;exact back a
  · intro v vt;obtain ⟨N,ns,zero⟩:=cover v vt
    let a:↥S:=⟨N,ns⟩
    exact ⟨G a,Finset.mem_image_of_mem _ (Finset.mem_univ a),image a _ (funext fun i=>(realRows_coord ..).trans (zero i))⟩
  rintro _ mem;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp mem
  exact ⟨a.val,hS _ a.2,le_antisymm (by rintro _ ⟨x,rfl⟩;exact ((E a).symm x).property) (by intro x hx;exact ⟨_,image a _ hx⟩)⟩

theorem Layout.fibres_finite {W:Set (Point n)} (L:Layout W d) (w:WeightCone d):(Trop W∩(realRows L.frame) ⁻¹' {w}).Finite:=by
  apply (L.jets.finite_toSet.image (fun f:Branch d n=>f w)).subset
  rintro v ⟨vt,(ve:realRows L.frame v=w)⟩
  obtain ⟨f,jf,hit⟩:=L.covers v vt
  exact ⟨f,jf,ve ▸ hit⟩
end EAC.ResultI.StrictCone.Newton16
end
