module
public import StrictOrdinaryPhysicalPatch16
public import OrdinaryWallCode16
public import OrdinaryDeficient16
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n:ℕ}{X:Set (Vec n)}{W:Set (Point n)}
/-- No-sheet gives a closed measure-zero envelope of the *actual*
undisplaced physical contact base. It is even a finite union of explicit
real lines through the origin; no measurability of projections is needed. -/
theorem contact_lines (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (A:Rows 2 n) (hi:Indep A)(dom:Dominant X (addMap A)):
    ∃K:Finset (Option ℝ),closure (physicalContact W X A)⊆⋃s:↥K,((realDiv s.val).ker:Set (WeightCone 2)):=by
  let C:=physicalContact W X A
  let L:=fun a:ℝ=>{t:ℝ|![a,t]∈C}
  have fs (a:ℝ)(nz:a≠0):(L a).Finite:=finite_wall_slopes hx dim conic wc wi no A hi dom a nz
  let K:Set (Option ℝ):={none} ∪ Option.some '' L 1 ∪ (fun t:ℝ=>some (-t)) '' L (-1)
  have fk:K.Finite:=((finite_singleton _).union ((fs 1 one_ne_zero).image _)).union ((fs (-1) (by norm_num)).image _)
  refine ⟨fk.toFinset,closure_minimal ?_ (isClosed_iUnion_of_finite fun s=>Submodule.closed_of_finiteDimensional _)⟩
  intro v mem
  have slice (a c:ℝ) (cp:0<c) (e:c*v 0=a):c*v 1∈L a:=by
    have vec:c • v=![a,c*v 1]:=by funext i;fin_cases i;exact e;rfl
    change ![a,c*v 1]∈C;rw [←vec];exact physical_smul conic mem cp
  have cut:∃s∈K,realDiv s v=0:=by
    rcases lt_trichotomy (v 0) 0 with neg|null|pos
    · let c:ℝ:= -(v 0)⁻¹
      have cp:0<c:=neg_pos.mpr (inv_lt_zero.mpr neg)
      have eq:c*v 0= -1:=by simp [c,neg.ne]
      have ss:some (-(c*v 1))∈K:=Or.inr ⟨_,slice (-1) c cp eq,rfl⟩
      refine ⟨_,ss,?_⟩
      change v 1-(-(c*v 1))*(v 0)=0
      linear_combination (v 1)*eq
    · exact ⟨none,Or.inl (Or.inl rfl),null⟩
    let c:ℝ:=(v 0)⁻¹
    have eq:c*v 0=1:=inv_mul_cancel₀ pos.ne'
    refine ⟨some (c*v 1),Or.inl (Or.inr ⟨_,slice 1 c (inv_pos.mpr pos) eq,rfl⟩),?_⟩
    change v 1-(c*v 1)*(v 0)=0
    linear_combination -(v 1)*eq
  obtain ⟨s,sm,z⟩:=cut
  exact mem_iUnion.mpr ⟨⟨s,fk.mem_toFinset.mpr sm⟩,z⟩

theorem null_contact (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (A:Rows 2 n) (hi:Indep A)(dom:Dominant X (addMap A)):
    volume (closure (physicalContact W X A))=0:=by
  obtain ⟨K,sub⟩:=contact_lines hx dim conic wc wi no A hi dom
  apply measure_mono_null sub
  apply measure_iUnion_null;intro s
  apply Measure.addHaar_submodule
  intro eq;obtain ⟨v,nz⟩:=realDiv_ne s.val
  exact nz (show v∈(realDiv s.val).ker from eq ▸ Submodule.mem_top)
end EAC.ResultI.StrictCone.Ordinary16
end
