module
public import StrictSlowCoordinates16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {I:Type} [Finite I]

def SlicePatch.Transverse {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}
    {Y:Set (Point (n-B.h))}{b:WeightCone 2}(T:SlicePatch L B F Y b):Prop:=
    ∀s t,T.direction s=realRows F.S (L.DAt b t)→s=0 ∧ t=0

theorem transverse_reduced_patches {R} (model:FiberModel V R W) (L:OrdinaryLift V W X)
    (B:FullBlock L.physical (center L.v)) (F:ResidualFrame L B)
:
    ∃Z:Set (Point n),∃b:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap B.L p.2=b) ∧
      ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
      Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧
      (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
      ∀ᶠv in 𝓝 L.v,∃T:SlicePatch L B F (imageClosure Z F.S) v,T.Transverse:=by
  obtain ⟨ι,inst,P,hd,bal,inside,cov⟩:=Newton16.actual_cell_bank model L.A L.rank
  have cover:=fun x (hx:x∈RegularFlat W L.A)=>cov x (subset_closure hx)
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
  have trans (s:Q)(t:WeightCone 2)(eq:f s=realRows F.S (L.DAt v t)):s=0 ∧ t=0:=by
    have xy:back s.val=L.DAt v t:=sub_eq_zero.mp (F.injective_cut _ (by rw [map_sub,zero,split.2.1,sub_self]) ((map_sub ..).trans (sub_eq_zero.mpr eq)))
    have dx:N (L.DAt v t)=0:=show L.DAt v t∈N.ker from ker.symm ▸ (LinearMap.mem_range_self _ t)
    have sz:s=0:=by apply Subtype.ext;change s.val=0;rw [←(P i).forward_back N (hd i) g s.val];exact (congrArg N xy).trans dx
    refine ⟨sz,?_⟩;rw [sz] at xy
    have dz:L.DAt v t=0:=xy.symm.trans (back.map_zero)
    exact (split.1 t).symm.trans ((congrArg (realRows L.A) dz).trans (map_zero _))
  refine ⟨⟨N,ker,f,inj,O,op,ne,δ,pos,fun u uo t tn ts=>?_⟩,trans⟩
  have ct:=con u uo t tn ts
  have hz:realRows B.L (r+t•back u.val)=0:=by rw [map_add,show realRows B.L r=0 from split.2.2,map_smul,zero,smul_zero,zero_add]
  have tz:=cuts (P i) (inside i) sur ⟨ct,hz⟩
  rw [image];refine ⟨_,tz,?_⟩;rw [map_add,map_smul];rfl
end EAC.ResultI.StrictCone.OrdLift16
end
