module
public import StrictOrdinaryCutSurvival16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
open OrdLift16 Freeze15 Freeze15.Rows
variable {n h:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {I:Type} [Finite I]
theorem retained_from_selected (P:I→Tropical.Cell (WeightCone n)) (A:Rows 2 n)
    (N:WeightCone n→L[ℝ](realRows A).ker)
    (nr:∀x:(realRows A).ker,N x.val=x)
    (inside:∀i,(P i).carrier⊆Trop W) (cover:∀z∈RegularFlat W A,∃i,z∈(P i).carrier):
    closure (RegularFlat W A) ⊆ Tropical.retained P N:=by
  apply closure_minimal _ (Tropical.closed_retained P N)
  intro z rz
  obtain ⟨i,ic⟩:=cover _ rz
  have kv:∀ᶠy in 𝓝 z,y∈(P i).carrier → realRows A y=0:=by
    filter_upwards [rz.2] with y g hy
    exact (in_kernel_iff _ _).mpr (g.mp (inside i hy))
  have sub:=(P i).directions_in_local (realRows A).toContinuousLinearMap z ic kv
  refine ⟨i,fun v vc vn=>?_,ic⟩
  let x:(realRows A).ker:=⟨v,sub vc⟩
  have eq:=nr x;rw [show N x.val=0 from vn] at eq
  exact congrArg Subtype.val eq.symm
theorem selected_cut_at (hc:ClosedG W) (ir:Irred W) (A:Rows 2 n) (H:Rows h n)
    (N:WeightCone n→L[ℝ](realRows A).ker) (nr:∀x:(realRows A).ker,N x.val=x)
    (keep:∀x,realRows H (N x).val=realRows H x) (rk:Indep H)
    (z:WeightCone n) (rz:z∈closure (RegularFlat W A)) (orth:realRows H z=0)
    (P:I→Tropical.Cell (WeightCone n)) (hd:Tropical.PureDim (F:=(realRows A).ker) P)
    (bal:Tropical.Balanced P) (inside:∀i,(P i).carrier⊆Trop W) (cover:∀x∈RegularFlat W A,∃i,x∈(P i).carrier):
    ∃Z:Set (Point n),∃b:Vec h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap H p.2=b) ∧
    ∃i,∃g:(P i).Good N,z∈(P i).carrier ∧
      Function.Surjective (fun p:(P i).S=>realRows H p.val) ∧
      ∃O:Set (cutTarget A H),IsOpen O ∧ O.Nonempty ∧ ∃δ:ℝ,0<δ ∧
      ∀u∈O,∀t:ℝ,0≤t→t<δ→
        z+t•((P i).back N (hd i) g u.val)∈(P i).carrier ∩ Trop Z:=by
  have onto0:Function.Surjective (fun x:(realRows A).ker=>realRows H x.val):=by
    intro q;obtain ⟨x,hx⟩:=real_rank H rk q
    exact ⟨N x,(keep x).trans hx⟩
  have active:(RegularFlat W A).Nonempty:=by
    by_contra noe;rw [not_nonempty_iff_eq_empty.mp noe,closure_empty] at rz;exact rz
  have dom:=dominant_full_tuple (Freeze15.flat_character_rank hc H A active onto0)
  obtain ⟨Z,b,cz,iz,sub,fix,all⟩:=actual_polyhedral_cuts hc ir H dom
  have retained:=retained_from_selected P A N nr inside cover rz
  obtain ⟨i,g,here,O,op,on,δ,pos,con⟩:=Tropical.uniform_subspace_cone P N hd bal z retained (cutTarget A H)
  let B:=(P i).back N (hd i) g
  have sur:Function.Surjective (fun p:(P i).S=>realRows H p.val):=by
    intro q
    obtain ⟨v,ve⟩:=onto0 q
    refine ⟨⟨B v,(P i).back_mem N (hd i) g v⟩,?_⟩
    change realRows H (B v)=q;rw [←keep,(P i).forward_back];exact ve
  refine ⟨Z,b,cz,iz,sub,fix,i,g,here,sur,O,op,on,δ,pos,fun u uo t tn ts=>?_⟩
  have ct:=con u uo t tn ts
  refine ⟨ct,all (P i) (inside i) sur ⟨ct,?_⟩⟩
  change realRows H (z+t•B u.val)=0
  rw [map_add,orth,zero_add,map_smul,←keep,(P i).forward_back,
    show realRows H u.val.val=0 from u.property,smul_zero]

theorem selected_sheet_cut {R} (model:FiberModel V R W) (L:OrdinaryLift V W X)
    (H:FullBlock L.physical (center L.v)) (P:I→Tropical.Cell (WeightCone n))
    (hd:Tropical.PureDim (F:=(realRows L.A).ker) P) (bal:Tropical.Balanced P)
    (inside:∀i,(P i).carrier⊆Trop W) (cover:∀x∈RegularFlat W L.A,∃i,x∈(P i).carrier):
    ∃N:WeightCone n→L[ℝ](realRows L.A).ker,N.ker=L.D.range ∧
    ∃Z:Set (Point n),∃b:Vec H.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap H.L p.2=b) ∧
    ∃i,∃g:(P i).Good N,realVector (L.S (center L.v))∈(P i).carrier ∧
      Function.Surjective (fun p:(P i).S=>realRows H.L p.val) ∧
      ∃O:Set (cutTarget L.A H.L),IsOpen O ∧ O.Nonempty ∧ ∃δ:ℝ,0<δ ∧
      ∀u∈O,∀t:ℝ,0≤t→t<δ → realVector (L.S (center L.v))+t•((P i).back N (hd i) g u.val)∈(P i).carrier ∩ Trop Z:=by
  obtain ⟨N,_,ker,keep,nr⟩:=L.displacing_projection H
  exact ⟨N,ker,selected_cut_at model.closed model.irred L.A H.L N nr keep H.rank _
    L.contact.self_of_nhds (L.project_D H).2.2 P hd bal inside cover⟩
end EAC.ResultI.StrictCone.FlatSlice16
end
