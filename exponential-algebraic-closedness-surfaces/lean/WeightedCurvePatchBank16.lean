module
public import WeightedRegularPatch16
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory TopologicalSpace
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
structure PatchBank (F:PhysPlane→ℂ)(S:Set PhysPlane) where
  C:ℕ→CurvePatch F
  P:ℕ→Set PhysPlane
  measurable:∀i,MeasurableSet (P i)
  sub:∀i,P i⊆(C i).O
  sep:Pairwise (Disjoint on P)
  total:⋃i,P i=S
  zero:∀q∈S,F q=0
def emptyPatch (F:PhysPlane→ℂ):CurvePatch F:=⟨0,0,∅,∅,isOpen_empty,isOpen_empty,fun _ h=>h.elim,fun _ h=>h.elim,fun _ h=>h.elim,fun _ h=>h.elim,fun _ h=>h.elim⟩
theorem patch_bank {F:PhysPlane→ℂ}{S:Set PhysPlane}(ms:MeasurableSet S)(root:∀q∈S,F q=0)
    (smooth:∀q∈S,smoothGerm F q):Nonempty (PatchBank F S):=by
  rcases S.eq_empty_or_nonempty with rfl|nz
  · exact ⟨⟨fun _=>emptyPatch F,fun _=>∅,fun _=>MeasurableSet.empty,fun _=>empty_subset _,fun _ _ _=>by simp,by simp,root⟩⟩
  choose A member using fun x:S=>make_patch (smooth x x.property)
  obtain ⟨T,tc,cov⟩:=isOpen_iUnion_countable (fun x:S=>(A x).O) (fun x=>(A x).oo)
  have nn:T.Nonempty:=by
    by_contra! no;obtain ⟨x,hx⟩:=nz
    have hit:x∈⋃i,(A i).O:=mem_iUnion.mpr ⟨⟨x,hx⟩,member _⟩
    rw [←cov,no] at hit;simp at hit
  obtain ⟨f,ran⟩:=tc.exists_eq_range nn
  let C:=fun j=>A (f j);let V:=fun j=>(C j).O
  have cover:S⊆⋃j,V j:=by intro x hx;have h:x∈⋃i,(A i).O:=mem_iUnion.mpr ⟨⟨x,hx⟩,member _⟩;rw [←cov,ran] at h;simpa only [biUnion_range] using h
  let P:=fun j=>S∩disjointed V j
  refine ⟨⟨C,P,fun j=>ms.inter (MeasurableSet.disjointed (fun i=>(C i).oo.measurableSet) j),
    fun j=>inter_subset_right.trans (disjointed_subset V j),fun i j ne=>(disjoint_disjointed V ne).mono inter_subset_right inter_subset_right,?_,root⟩⟩
  change (⋃j,S∩disjointed V j)=S
  rw [←inter_iUnion,iUnion_disjointed,inter_eq_left.mpr cover]
namespace PatchBank
variable {F:PhysPlane→ℂ}{S:Set PhysPlane}
def piece (B:PatchBank F S)(i:ℕ):Set ℂ:=(B.C i).D∩(B.C i).φ ⁻¹' B.P i
theorem pm (B:PatchBank F S)(i:ℕ):MeasurableSet (B.piece i):=by
  let c:=B.C i;let a:=c.D.piecewise c.φ (fun _=>0)
  have m:Measurable a:=c.φa.continuousOn.measurable_piecewise continuousOn_const c.od.measurableSet
  have eq:B.piece i=c.D∩a ⁻¹' B.P i:=by ext t;apply and_congr_right;intro mt;simp [a,mt,c]
  rw [eq];exact c.od.measurableSet.inter (m (B.measurable i))
theorem image_piece (B:PatchBank F S)(i:ℕ):(B.C i).φ '' B.piece i=B.P i:=by
  apply Subset.antisymm (by rintro _ ⟨z,m,rfl⟩;exact m.2)
  intro q m;have ss:q∈S:=B.total ▸ mem_iUnion.mpr ⟨i,m⟩
  have eq:=(B.C i).back q (B.sub i m) (B.zero q ss)
  exact ⟨(B.C i).τ q,⟨(B.C i).lands (B.sub i m),(show (B.C i).φ ((B.C i).τ q)∈B.P i by rw [eq];exact m)⟩,eq⟩
end PatchBank
end EAC.ResultI.Weighted15.Divisor16
end
