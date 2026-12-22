module
public import StrictOrdinaryValuedStart16
public import StrictToricDimension16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Phase15
open Return14 StrictCone StrictCone.Freeze15 StrictInitial
variable {n h k d:ℕ} {V W:Set (Point n)} {H:Rows h n} {S:Rows k n}
theorem residual_rank (cv:ClosedG V) (iv:Irred V) (hy:AtLeast (residualTotal V H S) id d):AtLeast V coords d:=by
  apply with_generic iv
  intro K _ _ _ q hq
  obtain ⟨s,hs⟩:=hy
  have lo:AtLeast V (residualSlot H S) d:=by
    refine ⟨s,fun f pf van=>hs f pf ?_⟩
    intro y hy
    exact hy (fun v=>f (fun i=>v (s i))) (pf.comp _ (fun _=>Poly.x _)) (by rintro _ ⟨p,vp,rfl⟩;exact van p vp)
  have reg(i:Fin ((n+h)+k)):RegularFn (fun p=>residualSlot H S p i):=by
    cases i using Fin.addCases with
    | left i=> simpa only [residualSlot,Fin.append_left] using slot_regular H i
    | right i=>simpa only [residualSlot,Fin.append_right,mixedSlot] using slot_regular S (i.natAdd n)
  have hl:=rank_low cv hq reg lo
  have inn {j:ℕ} (C:Rows j n) (i:Fin j):q (fun p=>monMap C p.2 i) ∈ (geom K).closure (ran q coords):=by
    rw [geom,AlgebraicIndependent.matroid_closure_eq]
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    have e:=block_comp cv hq (1:Rows n n) C (.inr i)
    rw [Matrix.mul_one,Count.HP.Path.Relative.block_id] at e
    exact e
  have incl:ran q (residualSlot H S)⊆(geom K).closure (ran q coords):=by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i=>
      cases i using Fin.addCases with
      | left i=>
        simp only [residualSlot,mixedSlot,Fin.append_left]
        apply (geom K).subset_closure
        exact ⟨.inl i,rfl⟩
      | right i=>simpa only [residualSlot,mixedSlot,Fin.append_left,Fin.append_right] using inn H i
    | right i=>simpa only [residualSlot,Fin.append_right] using inn S i
  exact rank_high hq (hl.trans (((geom K).cRk_mono incl).trans ((geom K).cRk_closure _).le))

theorem PhysicalChow.degree_identity (D:PhysicalChow V H S) (cv:ClosedG V) (iv:Irred V):
    trdeg ℂ (CoordRing (residualTotal V H S))=trdeg ℂ (CoordRing (actualBase V H))+D.C.d:=by
  classical
  let B:=actualBase V H
  let Y:=residualTotal V H S
  let :(coordIdeal B).IsPrime:=coordPrime B (mixed_prime cv iv H)
  have cd:=chow_data Y (residual_prime cv iv H S)
  have same:affineBase (a:=n+h) (n:=k) Y=B:=base_of_affine_lift H (residualSlot H S) (fun _ _=>first_append _ _)
  dsimp only at cd
  rw [same] at cd
  obtain ⟨C,dim,a,an,good⟩:=cd
  have hit:∃z:Vec (n+h),∃hz:z∈B,atPoint B z hz (a*D.h)≠0:=by
    by_contra! all
    exact (mul_ne_zero an D.hn) (points_separate B _ all)
  obtain ⟨z,hz,ok⟩:=hit
  let σ:=atPoint B z hz
  change σ (a*D.h)≠0 at ok
  rw [map_mul] at ok
  have l:=good σ (left_ne_zero_of_mul ok)
  have r:=(D.active σ (right_ne_zero_of_mul ok)).1
  have hl:=pure_geometric_rank l.1 l.2.1
  have hr:=pure_geometric_rank r.1 r.2.1
  have eq:C.d=D.C.d:=le_antisymm (le_of_not_gt (fun g=>hr.2 (hl.1.down g))) (le_of_not_gt (fun g=>hl.2 (hr.1.down g)))
  simpa [eq,Y,B] using dim

theorem PhysicalChow.degree_upper (D:PhysicalChow V H S)(surf:Surface V) (rank:AtLeast V (joint H) (h+2)):
    h+2+D.C.d≤n:=by
  have up:=coordinate_degree (residualTotal V H S) (residual_prime surf.1.1 surf.1.2.1 H S) (d:=n) (fun hi=>surf.2.1.2 (residual_rank surf.1.1 surf.1.2.1 hi))
  have low:=lower_degree (actualBase V H) (mixed_rank H rank)
  rw [D.degree_identity surf.1.1 surf.1.2.1] at up
  have z:= (add_le_add_left low (D.C.d:Cardinal)).trans up
  exact_mod_cast z
end EAC.ResultI.Phase15
end

