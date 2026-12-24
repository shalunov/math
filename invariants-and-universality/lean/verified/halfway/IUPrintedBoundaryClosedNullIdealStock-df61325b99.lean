import IUCantorPositiveBoundaryBodyStock
import IUPrintedEgglestonCategoryStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def boundaryWrite (x : Cantor) (n : ℕ) (b : Bool) : Cantor :=
  fun i=>if boundaryBlockStart n ≤ i ∧ i < boundaryBlockStart (n+1) then b else x i

theorem boundaryWrite_mem (x : Cantor) (n : ℕ) (b : Bool) :
    boundaryWrite x n b∈boundarySentinel n b := by
  funext i
  have hb : boundaryBlockStart n≤boundaryBlockStart n+i.val ∧
      boundaryBlockStart n+i.val<boundaryBlockStart (n+1) := by
    rw [boundaryBlockStart_succ]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
  simp [cantorBlockWord,boundaryWrite,hb]

theorem boundaryWrite_preserves_others (x : Cantor) {n j : ℕ} (h : n≠j) (b : Bool) :
    cantorBlockWord (boundaryBlockStart j) (boundaryBlockLength j) (boundaryWrite x n b) =
      cantorBlockWord (boundaryBlockStart j) (boundaryBlockLength j) x := by
  funext i
  suffices hn : ¬(boundaryBlockStart n ≤ boundaryBlockStart j+i.val ∧
      boundaryBlockStart j+i.val < boundaryBlockStart (n+1)) by
    simp [cantorBlockWord,boundaryWrite,hn]
  rcases lt_or_gt_of_ne h with h|h
  · have hs : boundaryBlockStart (n+1)≤boundaryBlockStart j :=
      boundaryBlockStart_strict.monotone (Nat.succ_le_of_lt h)
    omega
  · have hs := boundaryBlockStart_strict.monotone (Nat.succ_le_of_lt h)
    rw [boundaryBlockStart_succ] at hs
    have hi := i.isLt
    omega

theorem boundaryWrite_preserves_prefix (x : Cantor) (n L : ℕ) (h : L≤boundaryBlockStart n) (b : Bool) :
    boundaryWrite x n b∈PiNat.cylinder x L := by
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  simp [boundaryWrite,not_le.mpr (hi.trans_le h)]

theorem boundaryWrite_stays (a : Cantor) {x : Cantor} (hx : x∈boundaryBody a) (n : ℕ) :
    boundaryWrite x n (!(a (boundaryBlockLabel n)))∈boundaryBody a := by
  apply boundaryBody_mem.mpr
  intro j hj
  by_cases h : n=j
  · subst j
    exact Set.disjoint_left.mp (boundarySentinels_disjoint n (a (boundaryBlockLabel n)))
      hj (boundaryWrite_mem _ _ _)
  · exact boundaryBody_mem.mp hx j ((boundaryWrite_preserves_others x h _).symm.trans hj)

def boundaryHit (a : Cantor) (k : ℕ) : Set Cantor :=
  ⋃ n, if boundaryBlockLabel n=k then boundarySentinel n (!(a k)) else ∅

theorem boundaryHit_open (a : Cantor) (k : ℕ) : IsOpen (boundaryHit a k) := by
  refine isOpen_iUnion fun n=>?_
  split
  · exact (boundarySentinel_isClopen n _).2
  · exact isOpen_empty

theorem boundaryHit_mem {a x : Cantor} {k : ℕ} :
    x∈boundaryHit a k ↔ ∃ n, boundaryBlockLabel n=k ∧ x∈boundarySentinel n (!(a k)) := by
  simp only [boundaryHit,mem_iUnion]
  exact exists_congr fun n=>by
    by_cases h : boundaryBlockLabel n=k <;> simp [h]

theorem boundaryHit_dense_in_body (a : Cantor) (k : ℕ) :
    Dense ((Subtype.val : boundaryBody a→Cantor) ⁻¹' boundaryHit a k) := by
  apply dense_iff_inter_open.mpr
  intro U oU nU
  obtain ⟨V,oV,rfl⟩ := isOpen_induced_iff.mp oU
  obtain ⟨x,hx⟩ := nU
  obtain ⟨L,hL⟩ := cantorCylinder_subset_open oV hx
  obtain ⟨n,hn,hk⟩ := boundaryBlockLabel_occurs_above k L
  let y := boundaryWrite x.val n (!(a (boundaryBlockLabel n)))
  have hyC : y∈boundaryBody a := boundaryWrite_stays a x.property n
  have hyV : y∈V := hL (boundaryWrite_preserves_prefix x.val n L
    (hn.trans (le_boundaryBlockStart n)) _)
  have hyK : y∈boundaryHit a k := boundaryHit_mem.mpr ⟨n,hk,by
    simpa only [←hk] using boundaryWrite_mem x.val n (!(a (boundaryBlockLabel n)))⟩
  exact ⟨⟨y,hyC⟩,hyV,hyK⟩

theorem boundaryNull_dense_avoid_in_body (a : Cantor) {N : Set Cantor} (hN : fairHaar N=0) :
    Dense ((Subtype.val : boundaryBody a→Cantor) ⁻¹' Nᶜ) := by
  apply dense_iff_inter_open.mpr
  intro U oU nU
  obtain ⟨V,oV,rfl⟩ := isOpen_induced_iff.mp oU
  obtain ⟨x,hx⟩ := nU
  have hp := boundaryBody_positive_open a oV ⟨x.val,x.property,hx⟩
  by_contra hn
  have hsub : boundaryBody a∩V⊆N := by
    intro y hy
    by_contra hyN
    exact hn ⟨⟨y,hy.1⟩,hy.2,hyN⟩
  have hzero := measure_mono_null hsub hN
  exact hp.ne' hzero

def boundaryReaderGraph : Set (Cantor×Cantor) :=
  {p | p.2∈boundaryBody p.1 ∧ ∀ k, p.2∈boundaryHit p.1 k}

private theorem measurable_boundarySentinel_joint {f : Cantor→Bool} (hf : Continuous f) (n : ℕ) :
    MeasurableSet {p : Cantor×Cantor | p.2∈boundarySentinel n (f p.1)} := by
  have e : {p : Cantor×Cantor | p.2∈boundarySentinel n (f p.1)} =
      ⋂ i : Fin (boundaryBlockLength n), {p : Cantor×Cantor |
        p.2 (boundaryBlockStart n+i.val)=f p.1} := by
    ext p
    exact ⟨fun h=>mem_iInter.mpr (congrFun h),fun h=>funext fun i=>mem_iInter.mp h i⟩
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    (((continuous_apply (boundaryBlockStart n+i.val)).comp continuous_snd).measurable)
    ((hf.comp continuous_fst).measurable)

theorem boundaryReaderGraph_measurable : MeasurableSet boundaryReaderGraph := by
  have e : boundaryReaderGraph =
      (⋂ n, {p : Cantor×Cantor | p.2∈boundarySentinel n (p.1 (boundaryBlockLabel n))}ᶜ) ∩
      (⋂ k, ⋃ n, if boundaryBlockLabel n=k then
        {p : Cantor×Cantor | p.2∈boundarySentinel n (!(p.1 k))} else ∅) := by
    ext p
    simp only [boundaryReaderGraph, mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,boundaryBody_mem,
      mem_iUnion,boundaryHit_mem]
    exact and_congr_right fun _=>forall_congr' fun k=>exists_congr fun n=>by
      by_cases h : boundaryBlockLabel n=k <;> simp [h]
  rw [e]
  refine (MeasurableSet.iInter fun n=>(measurable_boundarySentinel_joint (continuous_apply _) n).compl).inter
    (MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun n=>?_ )
  split
  · exact measurable_boundarySentinel_joint
      ((continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply k)) n
  · exact MeasurableSet.empty

theorem boundaryReaderGraph_disjoint {a b x : Cantor}
    (ha : (a,x)∈boundaryReaderGraph) (hb : (b,x)∈boundaryReaderGraph) : a=b := by
  funext k
  by_contra hk
  obtain ⟨n,hn,hx⟩ := boundaryHit_mem.mp (ha.2 k)
  have he : Bool.not (a k)=b k := by
    cases ha':a k <;> cases hb':b k <;> simp_all
  have hxb : x∈boundarySentinel n (Bool.not (a k)) := hx
  rw [he] at hxb
  exact boundaryBody_mem.mp hb.1 n (by simpa only [hn] using hxb)

/-- The sigma-ideal generated by compact null sets on the actual Cantor probability space. -/
def InCompactNullSigmaIdeal (S : Set Cantor) : Prop :=
  ∃ N : ℕ→Set Cantor,(∀ n,IsCompact (N n) ∧ fairHaar (N n)=0) ∧ S⊆⋃ n,N n

set_option linter.style.haveILetI false in
theorem boundaryReaderGraph_section_outside (a : Cantor) :
    ¬ InCompactNullSigmaIdeal {x | (a,x)∈boundaryReaderGraph} := by
  rintro ⟨N,hN,hcov⟩
  let C := boundaryBody a
  letI : PolishSpace Cantor := PolishSpace.mk
  letI : PolishSpace C := (boundaryBody_closed a).polishSpace
  letI : Nonempty C := ⟨⟨(boundaryBody_nonempty a).choose,(boundaryBody_nonempty a).choose_spec⟩⟩
  let R (k : ℕ) : Set C := (Subtype.val : C→Cantor) ⁻¹' boundaryHit a k
  let D (n : ℕ) : Set C := (Subtype.val : C→Cantor) ⁻¹' (N n)ᶜ
  have hR (k : ℕ) : R k∈residual C :=
    residual_of_dense_open ((boundaryHit_open a k).preimage continuous_subtype_val)
      (boundaryHit_dense_in_body a k)
  have hD (n : ℕ) : D n∈residual C :=
    residual_of_dense_open ((hN n).1.isClosed.isOpen_compl.preimage continuous_subtype_val)
      (boundaryNull_dense_avoid_in_body a (hN n).2)
  have hFull : (⋂ k,R k)∩(⋂ n,D n)∈residual C :=
    inter_mem (countable_iInter_mem.mpr hR) (countable_iInter_mem.mpr hD)
  obtain ⟨x,hx,hd⟩ := (dense_of_mem_residual hFull).nonempty
  have hS : (a,x.val)∈boundaryReaderGraph :=
    ⟨x.property,fun k=>mem_iInter.mp hx k⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov hS)
  exact (mem_iInter.mp hd n) hn

theorem printed_boundary_at_closed_null_ideal_4_7_2 :
    ∃ G : Set (Cantor×Cantor),MeasurableSet G ∧
      (∀ a : Cantor,¬ InCompactNullSigmaIdeal {x | (a,x)∈G}) ∧
      ∀ A B : Set Cantor,(∃ a∈A,∃ b∈A,a≠b) → B.Nonempty → ¬ A×ˢB⊆G := by
  refine ⟨boundaryReaderGraph,boundaryReaderGraph_measurable,boundaryReaderGraph_section_outside,?_⟩
  rintro A B ⟨a,ha,b,hb,hn⟩ ⟨x,hx⟩ hsub
  exact hn (boundaryReaderGraph_disjoint (hsub ⟨ha,hx⟩) (hsub ⟨hb,hx⟩))

#print axioms boundaryReaderGraph_section_outside
#print axioms printed_boundary_at_closed_null_ideal_4_7_2

end
end InvariantsUniversality.Chapter4.Eggleston
