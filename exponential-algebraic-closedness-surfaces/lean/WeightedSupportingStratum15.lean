module
public import WeightedDefectiveLimit15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A true support point of the restriction to nonreal time is in the
closure of ONE moving stratum with fixed nonzero speed and fixed normal
nonzero on the original surface; no supp/restriction equality is used. -/
theorem supporting_stratum {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (e:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v) (B:J→Vec n→L[ℂ]ℂ)
    (R:MatrixRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0))
    (o:Fin (n+1)) (y:Vec (n+1)) (hy:y∈((R.mass o).restrict {u|timeIm u≠0}).support):
    ∃i j k l,rowSpeed p v i≠rowSpeed p v j ∧ (∃z∈S,(B k-B l) z≠0) ∧
      y∈closure (departing S (blockRow e p) (rowSpeed p v) B i j k l):=by
  let A:=blockRow e p;let a:=rowSpeed p v;let U:Set (Vec (n+1)):={u|timeIm u≠0}
  let s:= {h:(I×I)×(J×J)//a h.1.1≠a h.1.2 ∧ ∃z∈S,(B h.2.1-B h.2.2) z≠0}
  let G (h:s):=departing S A a B h.val.1.1 h.val.1.2 h.val.2.1 h.val.2.2
  have hm:U∈ae ((R.mass o).restrict U):=ae_restrict_mem (by exact (timeIm.continuous.isOpen_preimage _ isOpen_compl_singleton).measurableSet)
  have hs:(R.mass o).support∈ae ((R.mass o).restrict U):=ae_restrict_of_ae Measure.support_mem_ae
  have ha:(⋃h:s,G h)∈ae ((R.mass o).restrict U):=by
    filter_upwards [hm,hs] with x off supp
    obtain ⟨xs,i,j,k,l,speed,live,cell⟩:=physical_hit e p v ds B x (R.support_contact o supp)
    exact mem_iUnion.mpr ⟨⟨((i,j),(k,l)),speed,live⟩,⟨xs,cell⟩,off⟩
  have hy':y∈closure (⋃h:s,G h):=Measure.support_subset_of_isClosed isClosed_closure (mem_of_superset ha subset_closure) hy
  rw [closure_iUnion_of_finite] at hy'
  obtain ⟨h,mh⟩:=mem_iUnion.mp hy'
  exact ⟨_,_,_,_,h.property.1,h.property.2,mh⟩
end EAC.ResultI.Weighted15.Fan
end
