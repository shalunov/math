module
public import WeightedFaceDirections15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Finitely many weighted complex directions on the discarded wall
in the actual support of the restricted positive current. The only
exceptional-set input concerns the original good, dominant face contacts;
no information about the defective strata, singular support or its
directions is supplied. One finite set works for all diagonal measures. -/
theorem finite_zero_directions {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (w:Fin n→ℕ) (wp:∀i,0<w i) (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v) (B:J→Vec n→L[ℂ]ℂ)
    {a b:ℕ} (ap:0<a) (bp:0<b) (aw:RowWeights S w a (blockRow e p)) (bw:RowWeights S w b B)
    (f:Normal14.BP n) (van:∀x∈goodContacts S (blockRow e p) B,eval x f=0) (non:∃x∈S,eval x f≠0)
    (R:MatrixRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0)):
    ∃T:Set (Vec n),T.Finite ∧ ∀o:Fin (n+1),∀y∈((R.mass o).restrict {u|timeIm u≠0}).support,timeIm y=0→tailVec y≠0→
    ∃z∈T,∃t:ℂ,t≠0 ∧ tailVec y=weightScale w t z:=by
  let A:=blockRow e p;let speed:=rowSpeed p v
  obtain ⟨T0,fin,good⟩:=good_finite_directions pr up w wp act A B aw bw f van non
  let K:Type _:= {s:J×J//∃x∈S,(B s.1-B s.2) x≠0}
  have one (o:K):∃H:Set (Vec n),H.Finite ∧ ∀x∈S,(B o.val.1-B o.val.2) x=0→x≠0→∃z∈H,∃t:ℂ,t≠0 ∧ x=weightScale w t z:=
    kernel_directions pr up w wp act B bw o.val.1 o.val.2 o.property
  choose H hf useH using one
  refine ⟨T0∪⋃o:K,H o,fin.union (finite_iUnion hf),?_⟩
  intro o y supp wall nz
  obtain ⟨i,j,k,l,d,live,lim⟩:=supporting_stratum pr up P dom e p v ds B R o y supp
  have mem:y∈tieCell S A speed B i j k l:=closure_minimal inter_subset_left (closed_tieCell (StrictCone.prime_usual_closed pr) A speed B i j k l) lim
  by_cases rank:Dominant S (fun z=>![(A i-A j) z,(B k-B l) z])
  · obtain ⟨xs,eq,top,feq,ftop⟩:=mem
    simp only [score,wall,mul_zero,add_zero] at eq top
    obtain ⟨z,zt,t,tn,pres⟩:=good _ ⟨xs,i,j,k,l,rank,⟨eq,top⟩,feq,ftop⟩ nz
    exact ⟨z,Or.inl zt,t,tn,pres⟩
  · have hz:=defective_wall_zero pr A speed B i j k l d live ap bp (normals_dilate act aw bw i j k l) rank y lim wall
    let h:K:=⟨(k,l),live⟩
    obtain ⟨z,zt,t,tn,pres⟩:=useH h (tailVec y) mem.1 hz.2 nz
    exact ⟨z,Or.inr (mem_iUnion.mpr ⟨h,zt⟩),t,tn,pres⟩
end EAC.ResultI.Weighted15.Fan
end
