module
public import StrictSlowJacobian16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Freeze15 Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
set_option backward.isDefEq.respectTransparency false in
theorem CoordinatesAt.residual_projection (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b))
    {Y:Set (Point (n-B.h))}(T:SlicePatch L B F Y b)(trans:T.Transverse)
    (rank:finrank ℝ (cutTarget L.A B.L)+B.h+2=n):
    (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧ ∃e:cutTarget L.A B.L ≃ₗ[ℝ] C.read.ker,
      ∀x,(e x).val=C.N (T.direction x):=by
  obtain ⟨right,rg,_⟩:=C.derivative an
  have kill z:C.read (C.N z)=0:=by change C.read (z-C.J (C.read z))=0;rw [map_sub,right,sub_self]
  have kernel:C.N.ker=C.J.range:=by
    ext z;change z-C.J (C.read z)=0 ↔ _
    refine ⟨fun h=>⟨C.read z,(sub_eq_zero.mp h).symm⟩,?_⟩
    rintro ⟨u,rfl⟩;rw [right,sub_self]
  let A:cutTarget L.A B.L→ₗ[ℝ]C.read.ker:=(C.N.comp T.direction).codRestrict _ (fun x=>kill _)
  have null (x:cutTarget L.A B.L)(dead:A x=0):x=0:=by
    have z:T.direction x∈C.N.ker:=congrArg Subtype.val dead
    rw [kernel] at z;obtain ⟨t,eq⟩:=z;obtain ⟨v,ve⟩:=rg t
    exact (trans x v (eq.symm.trans ve)).1
  have inj:Function.Injective A:=by
    intro x y eq;apply sub_eq_zero.mp;apply null;exact (A.map_sub x y).trans (sub_eq_zero.mpr eq)
  have sur:Function.Surjective C.read:=fun x=>⟨C.J x,right x⟩
  have dim:=C.read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur] at dim
  have d:finrank ℝ (cutTarget L.A B.L)=finrank ℝ C.read.ker:=by
    simp at dim;omega
  have onto:Function.Surjective A:=by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj];exact d
  exact ⟨kill,kernel,LinearEquiv.ofBijective A ⟨inj,onto⟩,fun _=>rfl⟩

theorem CoordinatesAt.order_pullback (C:CoordinatesAt F b){f u:Vec 3→ℂ}{k:ℤ}
    (order:OrderUnit f (center b) k u):OrderUnit (f∘C.G) (center C.v) k (u∘C.G):=by
  have an:AnalyticAt ℂ u (C.G (center C.v)):=C.atv.symm ▸ order.1
  have cont:Tendsto C.G (𝓝 (center C.v)) (𝓝 (center b)):=by simpa only [C.atv] using C.analyticG.continuousAt.tendsto
  refine ⟨an.comp C.analyticG,by simpa only [Function.comp_apply,C.atv] using order.2.1,?_⟩
  filter_upwards [cont.eventually order.2.2,C.right] with z h eq nz
  simpa only [Function.comp_apply,eq.2] using h (eq.2 ▸ nz)

theorem CoordinatesAt.O1_pullback (C:CoordinatesAt F b){a:ℕ}{J:Type} [Fintype J]
    {D:Set (Vec a)} {τ:Vec 3→CoordRing D→ₐ[ℂ]ℂ} {A Q:J→CoordRing D} {h:CoordRing D} {k:J→ℤ}{u:J→Vec 3→ℂ}
    (good:CoefficientsOn τ A Q h (center b) k u):CoefficientsOn (τ∘C.G) A Q h (center C.v) k (fun j=>u j∘C.G):=by
  have cont:Tendsto C.G (𝓝 (center C.v)) (𝓝 (center b)):=by simpa only [C.atv] using C.analyticG.continuousAt.tendsto
  refine ⟨?_,fun j live=>C.order_pullback (good.2 j live)⟩
  filter_upwards [cont.eventually good.1,C.right] with z hz eq nz;exact hz (eq.2 ▸ nz)
end EAC.ResultI.StrictCone.OrdLift16
end
