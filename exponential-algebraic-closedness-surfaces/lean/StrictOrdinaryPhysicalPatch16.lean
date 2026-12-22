module
public import StrictActualBalancedFan16
public import StrictFixedReducedPatch16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)}
theorem Catalogue.bank_inside {L:Layout W d}(C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ):
    (C.bank i).carrier⊆Trop W:=by rw [C.bank_carrier];exact C.carrier_subset M ih _ _ i.val.2.2 i.property
theorem Catalogue.bank_covers {W:Set (Point (d+2))}{L:Layout W d}(C:Catalogue L)(M:Model W e)(ih:Fin d)
    (A:Rows 2 (d+2))(hi:Indep A):∀x∈closure (RegularFlat W A),∃i,x∈(C.bank i).carrier:=by
  intro x hx
  obtain ⟨σ,j,jf,pos,v,vp,eq⟩:=(C.mem_support x).mp (C.covers_regular M ih A hi hx)
  have pl:(patch C.walls σ).Nonempty:=by by_contra ne;rw [not_nonempty_iff_eq_empty.mp ne,closure_empty] at vp;exact vp
  let i:Occupied C.occ:=⟨(⟨σ,pl⟩,⟨j,jf⟩),pos⟩
  exact ⟨i,C.bank_carrier i ▸ ⟨v,vp,eq⟩⟩

def originCell (n:ℕ):Cell (WeightCone n) where
  o:=0;S:=⊥;m:=0;a:=Fin.elim0;b:=Fin.elim0;pos:=fun k=>k.elim0;facet:=fun k=>k.elim0
theorem actual_cell_bank {V W:Set (Point n)}{R} (model:FiberModel V R W)
    (A:Rows 2 n)(hi:Indep A):
    ∃(I:Type) (_:Fintype I) (P:I→Cell (WeightCone n)), PureDim (F:=(realRows A).ker) P ∧ Balanced P ∧
      (∀i,(P i).carrier⊆Trop W) ∧ (∀x∈closure (RegularFlat W A),∃i,x∈(P i).carrier):=by
  classical
  have bound:2≤n:=by simpa using (realRows A).finrank_le_finrank_of_surjective (real_rank A hi)
  obtain ⟨d,rfl⟩:∃d,n=d+2:=⟨n-2,by omega⟩
  have m:Model W d:=by simpa using Model.of_fiber model
  cases d with
  | zero =>
    let P:=fun _:Unit=>originCell 2
    have rank:=ker_dimension A hi
    have bot: (realRows A).ker=⊥:=Submodule.finrank_eq_zero.mp rank
    refine ⟨Unit,inferInstance,P,fun i=>?_,fun _ _ k=>k.elim0,?_,?_⟩
    · change finrank ℝ (⊥:Submodule ℝ (WeightCone 2))=finrank ℝ (realRows A).ker
      rw [rank];exact Submodule.finrank_eq_zero.mpr rfl
    · intro i z hz;have z0:z=0:=by simpa [P,originCell] using hz.1
      exact z0 ▸ zero_trop model.irred.1 model.closed.1
    · intro x hx
      have xk:=Ordinary16.regular_ker A hx;rw [bot] at xk
      have xx:x=0:=xk;subst x
      exact ⟨(),by constructor <;> simp [P,originCell]⟩
  | succ d =>
    obtain ⟨L⟩:=actual_layout m;obtain ⟨C⟩:=common_catalogue L
    refine ⟨Occupied C.occ,inferInstance,C.bank,fun i=>?_,C.balanced_bank m 0,C.bank_inside m 0,C.bank_covers m 0 A hi⟩
    change finrank ℝ (C.bank i).S=finrank ℝ (realRows A).ker
    rw [ker_dimension A hi];simpa [Cell.Pure] using C.pure_bank i
end EAC.ResultI.StrictCone.Newton16

namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{R}
theorem actual_reduced_patches (model:FiberModel V R W) (L:OrdinaryLift V W X)
    (B:FullBlock L.physical (center L.v)) (F:ResidualFrame L B):
    ∃Z:Set (Point n),∃b:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap B.L p.2=b) ∧
      ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
      Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧
      (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
      ∀ᶠv in 𝓝 L.v,Nonempty (SlicePatch L B F (imageClosure Z F.S) v):=by
  obtain ⟨I,inst,P,hd,bal,inside,cover⟩:=Newton16.actual_cell_bank model L.A L.rank
  exact fixed_reduced_patches model L B F P hd bal inside (fun x hx=>cover x (subset_closure hx))
end EAC.ResultI.StrictCone.OrdLift16
end
