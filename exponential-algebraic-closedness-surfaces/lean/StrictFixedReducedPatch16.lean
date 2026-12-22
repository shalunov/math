module
public import StrictLocalDisplacement16
public import StrictSelectedCutSurvival16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {I:Type} [Finite I]

theorem ResidualFrame.injective_cut {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)}
    (F:ResidualFrame L B) (w:WeightCone n) (hz:realRows B.L w=0) (iz:realRows F.S w=0):w=0:=by
  calc w=realRows (B.baseLift*B.L+F.R*F.S) w:=by rw [F.blocks.2.1,rows_one]
       _=realRows (B.baseLift*B.L) w+realRows (F.R*F.S) w:=by ext i;simp [realRows_coord,wt,add_mul,Finset.sum_add_distrib]
       _=0:=by rw [rows_comp,rows_comp,hz,iz,map_zero,map_zero,add_zero]

structure SlicePatch (L:OrdinaryLift V W X) (B:FullBlock L.physical (center L.v))
    (F:ResidualFrame L B) (Y:Set (Point (n-B.h))) (v:WeightCone 2) where
  N:WeightCone n→L[ℝ](realRows L.A).ker
  kernel:N.ker=(L.DAt v).range
  direction:cutTarget L.A B.L→ₗ[ℝ]WeightCone (n-B.h)
  faithful:Function.Injective direction
  O:Set (cutTarget L.A B.L)
  op:IsOpen O
  ne:O.Nonempty
  scale:ℝ
  pos:0<scale
  patch:∀u∈O,∀t:ℝ,0≤t→t<scale → realRows F.S (L.leading v)+t•direction u∈Trop Y

/-- Pick one actual residual-torus irreducible H-fibre *before* choosing any
coefficient tests or moving ordinary center. All sufficiently near imaginary
centers have the full-dimensional cone in that same physical variety.
Only a selected, balanced finite top-cell bank covering the old regular
locus is required; extraneous lower-dimensional strata are immaterial. -/
theorem fixed_reduced_patches {R} (model:FiberModel V R W) (L:OrdinaryLift V W X)
    (B:FullBlock L.physical (center L.v)) (F:ResidualFrame L B)
    (P:I→Tropical.Cell (WeightCone n)) (hd:Tropical.PureDim (F:=(realRows L.A).ker) P)
    (bal:Tropical.Balanced P) (inside:∀i,(P i).carrier⊆Trop W)
    (cover:∀x∈RegularFlat W L.A,∃i,x∈(P i).carrier):
    ∃Z:Set (Point n),∃b:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap B.L p.2=b) ∧
      ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
      Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧
      (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
      ∀ᶠv in 𝓝 L.v,Nonempty (SlicePatch L B F (imageClosure Z F.S) v):=by
  obtain ⟨N0,_,_,keep0,_⟩:=L.displacing_projection B
  have onto:Function.Surjective (fun x:(realRows L.A).ker=>realRows B.L x.val):=by
    intro q;obtain ⟨x,hx⟩:=real_rank B.L B.rank q;exact ⟨N0 x,(keep0 x).trans hx⟩
  have dim:=cut_dimension L.A B.L onto
  have base:finrank ℝ (realRows L.A).ker + 2=n:=by
    have eq:=(realRows L.A).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (real_rank _ L.rank)] at eq
    simpa [Nat.add_comm] using eq
  have act:(RegularFlat W L.A).Nonempty:=by
    by_contra hn;have r:=L.contact.self_of_nhds
    rw [not_nonempty_iff_eq_empty.mp hn,closure_empty] at r;exact r
  have dom:=dominant_full_tuple (flat_character_rank model.closed B.L L.A act onto)
  obtain ⟨Z,b,cz,iz,inc,fix,cuts⟩:=actual_polyhedral_cuts model.closed model.irred B.L dom
  obtain ⟨p,pp⟩:=model.fixed
  obtain ⟨cy,iy,_,image⟩:=F.reduced_variety cz iz p b (fun z zc=>pp z (inc zc)) fix
  refine ⟨Z,b,cz,iz,inc,fix,cy,iy,image,by omega,?_⟩
  filter_upwards [L.local_split B,L.contact] with v split cont
  let r:=L.leading v
  obtain ⟨N,_,ker,keep,nr⟩:=split_projection L.A B.L (L.DAt v) split.1 split.2.1
  have retained:=retained_from_selected P L.A N nr inside cover cont
  let Q:=cutTarget L.A B.L
  obtain ⟨i,g,here,O,op,ne,δ,pos,con⟩:=Tropical.uniform_subspace_cone P N hd bal r retained Q
  let back:=(P i).back N (hd i) g
  have sur:Function.Surjective (fun z:(P i).S=>realRows B.L z.val):=by
    intro y;obtain ⟨z,e⟩:=onto y
    exact ⟨⟨back z,(P i).back_mem N _ _ z⟩,by change realRows B.L (back z)=_;rw [←keep,(P i).forward_back];exact e⟩
  let f:Q→ₗ[ℝ]WeightCone (n-B.h):=(realRows F.S).comp (back.toLinearMap.comp Q.subtype)
  have zero (u:Q):realRows B.L (back u.val)=0:=by rw [←keep,(P i).forward_back];exact u.property
  have inj:Function.Injective f:=by
    intro a b e
    have zz:f (a-b)=0:=(f.map_sub a b).trans (sub_eq_zero.mpr e)
    have null:=F.injective_cut _ (zero (a-b)) zz
    have eq:=congrArg N null
    change N ((P i).back N (hd i) g (a-b).val)=N 0 at eq
    rw [(P i).forward_back,map_zero] at eq
    exact sub_eq_zero.mp (Subtype.ext eq)
  refine ⟨⟨N,ker,f,inj,O,op,ne,δ,pos,fun u uo t tn ts=>?_⟩⟩
  have ct:=con u uo t tn ts
  have hz:realRows B.L (r+t•back u.val)=0:=by rw [map_add,show realRows B.L r=0 from split.2.2,map_smul,zero,smul_zero,zero_add]
  have tz:=cuts (P i) (inside i) sur ⟨ct,hz⟩
  rw [image];refine ⟨_,tz,?_⟩;rw [map_add,map_smul];rfl
end EAC.ResultI.StrictCone.OrdLift16
end
