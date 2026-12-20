module
public import SKBlockProof
public import SKPressurePhysicalAdapter
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem corrected_cont (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) :
    Continuous F := by
  apply LipschitzWith.continuous (K:=1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,abs_le]
  exact ⟨by linarith [corrected_lip hg hb h y x,norm_sub_rev x y],corrected_lip hg hb h x y⟩

theorem corrected_support (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (x : Kern) :
    ∃ D : Kern, ∀ y, inner ℝ y D - F y ≤ inner ℝ x D - F x := by
  have c : Convex ℝ {p : Kern × ℝ | F p.1 < p.2} := by
    simpa using (corrected_convex hg hb h).convex_strict_epigraph
  obtain ⟨f,r⟩ := geometric_hahn_banach_point_open c
    (isOpen_lt ((corrected_cont hg hb h).comp continuous_fst) continuous_snd)
    (show (x,F x) ∉ {p : Kern × ℝ | F p.1 < p.2} from lt_irrefl (F x))
  let a := f (0,1)
  let l := f.comp (ContinuousLinearMap.inl ℝ Kern ℝ)
  have e (y : Kern) (t : ℝ) : f (y,t) = l y + t*a := by
    rw [show (y,t) = (y,0) + t • ((0,1) : Kern × ℝ) by ext <;> simp,map_add,map_smul]
    rfl
  have v (y : Kern) (t : ℝ) (ht : F y < t) : l x + F x*a < l y + t*a := by
    rw [← e,← e]
    exact r (y,t) ht
  have ha : 0 < a := by linarith [v x (F x+1) (lt_add_one _)]
  let d := (InnerProductSpace.toDual ℝ Kern).symm ((-a⁻¹) • l)
  have w (y : Kern) : inner ℝ y d * a = -l y := by
    unfold d
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply ]
    change (-a⁻¹ * l y) * a = _
    field_simp
  refine ⟨d,fun y => ?_⟩
  by_contra! hy
  have o := v y (F x + inner ℝ y d - inner ℝ x d) (by linarith)
  linarith [w x,w y]

theorem microscopic_biconjugate (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (x : Kern) : IsGreatest (Set.range (SKPressureContact.marked (effDom F) (conj F) x)) (F x) := by
  obtain ⟨D,q⟩ := corrected_support hg hb h x
  have u : inner ℝ x D - F x ∈ upperBounds (dualValues F D) := by
    rintro _ ⟨y,rfl⟩
    exact q y
  let d : effDom F := ⟨D,⟨_,u⟩⟩
  have e : conj F d = inner ℝ x D - F x := by
    exact (show IsGreatest (dualValues F D) (inner ℝ x D - F x) from
      ⟨Set.mem_range_self x,u⟩).csSup_eq
  constructor
  · exact ⟨d,by rw [SKPressureContact.marked,e];change inner ℝ x D - _ = _;ring⟩
  rintro _ ⟨z,rfl⟩
  have p : inner ℝ x z.val - F x ≤ conj F z := le_csSup z.property (Set.mem_range_self x)
  rw [SKPressureContact.marked]
  linarith

theorem physical_dual_sup (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K : Kern) :
    IsLUB (Set.range (dual (effDom F) (conj F) K (β^2/4))) (envelope β F K) := by
  apply dual_isLUB_of_trial _ _ F _ _ _ (fun x => (microscopic_biconjugate hg hb h x).isLUB)
    (by positivity) Set.univ (Set.subset_univ _)
  rw [Set.image_univ]
  exact isLUB_ciSup (contact_bdd hg hb h K)

theorem physical_dual_contact (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (e : contactValue β F K D = envelope β F K) :
    (∃ d : effDom F, d.val = D ∧ dual (effDom F) (conj F) K (β^2/4) d = envelope β F K) ∧
    HasFDerivAt F (InnerProductSpace.toDual ℝ Kern D) (shiftedMark (β^2/4) K D) :=
  ⟨global_trial_attainer _ _ F K _ _ (by positivity : 0 < β^2/4)
    (fun d => (physical_dual_sup hg hb h K).1 (Set.mem_range_self d)) D e
    (microscopic_biconjugate hg hb h _).1,contact_derivative hg hb h e⟩

-- REPORTS
end SK
end
end
#check SK.corrected_cont
#print axioms SK.corrected_cont
#check SK.corrected_support
#print axioms SK.corrected_support
#check SK.microscopic_biconjugate
#print axioms SK.microscopic_biconjugate
#check SK.physical_dual_sup
#print axioms SK.physical_dual_sup
#check SK.physical_dual_contact
#print axioms SK.physical_dual_contact
