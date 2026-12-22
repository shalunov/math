module
public import BandEndpoints14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo Uniform.Capture14
variable {S I : Type} {n : ℕ}
theorem finite_boolean_boundaries {J:Type} [Fintype J] {P:J→S×ℝ→Prop} (h:∀j,BoundaryFinite (P j))
    (accept : (J→Prop)→Prop) : BoundaryFinite (fun z=>accept (fun j=>P j z)) := by
  classical
  choose K hK using h
  refine ⟨∑j,K j,fun x=>?_⟩
  choose T hT loc using fun j=>hK j x
  refine ⟨Finset.univ.biUnion T,(Finset.card_biUnion_le ..).trans (Finset.sum_le_sum fun j _=>hT j),fun t ht=>?_⟩
  have ev(j:J) := loc j t (fun h=> ht (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩))
  filter_upwards [eventually_all.mpr ev] with y hy
  have eq : (fun j=>P j (x,y))=(fun j=>P j (x,t)) := funext (fun j=>propext (hy j))
  rw [eq]
theorem branch_abs {L : Finset (Equation I n)} (j : BandBranch L) {q w y} (h : BranchRow j q w y) : |y|≤1 := by
  rcases j with j|⟨p,tag⟩
  · change y=endValue j at h;rw [h];cases j <;> norm_num [endValue]
  exact h.1
theorem swept_box {L : Finset (Equation I n)} (F : (I→ℝ)→Set (Space (n+1))) (j k : BandBranch L) (q : I→ℝ) (v : ℝ→Space n) :
    ∀y∈swept F j k q v,|y|≤1 := by
  rintro y ⟨t,⟨l,u,hl,hu,H⟩,s,hs,ey⟩
  rw [ey,bfun_eq j hl,bfun_eq k hu]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le),abs_of_nonneg hs.1.le]
  nlinarith [mul_le_mul_of_nonneg_left (branch_abs j hl) (sub_nonneg.mpr hs.2.le),
    mul_le_mul_of_nonneg_left (branch_abs k hu) hs.1.le]
/-- Uniformly bounded boundary for the box-clipped output, with no
restriction on witness, parameter, or the circuit intermediates. -/
theorem witness_box_boundary {A : Params (S×ℝ)} (H : ControlledRing A) {q : S→I→ℝ} {v : S→ℝ→Space n}
    (hq : ∀i,A.test (fun z : S×ℝ=>q z.1 i)) (hv : ∀i,A.test (fun z : S×ℝ=>v z.1 z.2 i))
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    BoundaryFinite (fun z:S×ℝ=>|z.2|≤1 ∧ z.2∈shadow F (q z.1) (v z.1)) := by
  obtain ⟨L,hl⟩ := exact_sweeps hf
  let J := BandBranch L × BandBranch L
  let P (i:J) := fun z:S×ℝ=>z.2∈swept F i.1 i.2 (q z.1) (v z.1)
  have hP (i:J) : BoundaryFinite (P i) := swept_boundary H hq hv hf i.1 i.2
  have eq (z:S×ℝ) : (∃i,P i z) ↔ |z.2|≤1 ∧ z.2∈shadow F (q z.1) (v z.1) := by
    constructor
    · rintro ⟨⟨j,k⟩,h⟩; exact ⟨swept_box F j k _ _ _ h,swept_sub F j k _ _ h⟩
    rintro ⟨box,hit⟩;obtain ⟨j,k,h⟩:=hl _ _ _ box hit;exact ⟨⟨j,k⟩,h⟩
  simpa only [←eq] using finite_boolean_boundaries hP (fun h=>∃i,h i)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
