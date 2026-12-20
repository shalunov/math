module
public import SKCloneOriginalSplitReadCoreSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ} {Γ β : ℝ}

theorem clone_scalar_pull_unit_bound {F G : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (hG : Tame G) (hcap : ∀ x,|G x|≤1)
    (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (s : ℝ) (l : ℕ) (x : ℝ) :
    |pull s w l F G x|≤1 := by
  induction l generalizing w x with
  | zero => exact hcap x
  | succ l ih =>
    let w' := shiftSeq w
    let F' := heatTower w' (fun _=>s) l F
    let G' := pull s w' l F G
    obtain ⟨C',hF'⟩ := heat_tree_control (w:=w') l (fun _=>s) hF (fun j=>hw (j+1))
    have hG' : Tame G' := clone_scalar_pull_tame hF hG w' (fun j=>hw (j+1)) s l
    have : IsProbabilityMeasure (spatialLaw F' (w 0) s x) := spatial_prob hF' (w 0) s x
    rw [pull_left,← spatial_integral hG'.1,← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs]
      exact ih w' (fun j=>hw (j+1)) y))).trans_eq (by simp)

def cloneOriginalSingleSpinRead (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ)
    (B : History 1→ℝ) (y : ℝ) :=
  ∫ p,B p ∂cloneOriginalTerminalKernel hΓ hβ X T y

theorem clone_original_single_spin_read_tame (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ)
    {B : History 1→ℝ} (hB : Measurable B) (hcap : ∀ p,|B p|≤1) :
      Tame (cloneOriginalSingleSpinRead hΓ hβ X T B) ∧
        ∀ y,|cloneOriginalSingleSpinRead hΓ hβ X T B y|≤1 := by
  let K := cloneOriginalTerminalKernel hΓ hβ X T
  have m : Measurable (cloneOriginalSingleSpinRead hΓ hβ X T B) :=
    (hB.stronglyMeasurable.integral_kernel (κ:=K)).measurable
  have b (y : ℝ) : |cloneOriginalSingleSpinRead hΓ hβ X T B y|≤1 := by
    have : IsProbabilityMeasure (K y) := inferInstance
    change |∫ p,B p ∂K y|≤1
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ (fun p=>by
      rw [Real.norm_eq_abs]
      exact hcap p))).trans_eq (by simp)
  exact ⟨⟨m,1,b⟩,b⟩

/-- The literal finite original clone prediction for a product of
one-loop tests is the actual common Pass12 pull to the split,
followed by independent actual Pass12 pulls at the shared bias.
In particular this applies to all time-mean monomial words used
in the original retained group, without replacing their tests. -/
theorem clone_original_split_finite_predictor (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (X : Kern) (T : ℝ) (B : Fin d→History 1→ℝ)
    (hb : ∀ i,Measurable (B i)) (hcap : ∀ i p,|B i p|≤1)
    (a b : ℕ) (w₀ w₁ : ℕ→ℝ) (h₀ : ∀ j,0≤w₀ j) (h₁ : ∀ j,0≤w₁ j) (s₀ s₁ x : ℝ) :
    let F := printedScalarTerminal Γ β X T
    let M := cloneActualTerminalLog Γ β X T 0 (fun p : Fin d→History 1=>∏ i,B i (p i))
    let K := cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T
    let Z := fun y=>∫ p,∏ i,B i (p i) ∂K y
    let C₁ := cloneGroupBackward M b (clonePhysicalStaticDriver 0 (fun _=>s₁)) w₁
    let Z₁ := cloneGroupRead M Z b (clonePhysicalStaticDriver 0 (fun _=>s₁)) w₁
    cloneGroupRead C₁ Z₁ a (clonePhysicalStaticDriver (fun _=>s₀) 0)
        (fun j=>w₀ j/(d:ℝ)) (fun _=>x) =
      pull s₀ w₀ a (heatTower w₁ (fun _=>s₁) b F)
        (fun y=>∏ i,pull s₁ w₁ b F (cloneOriginalSingleSpinRead hΓ hβ X T (B i)) y) x := by
  intro F M K Z C₁ Z₁
  let G (i : Fin d) := cloneOriginalSingleSpinRead hΓ hβ X T (B i)
  have hG (i : Fin d) := clone_original_single_spin_read_tame hΓ hβ X T (hb i) (hcap i)
  have hF : controlledLog |F 0| F := by
    refine ⟨(continuous_iff_continuousAt.mpr
      fun y=>(scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,?_⟩
    intro y
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have eM : M = fun y : Fin d→ℝ=>∑ i,F (y i) :=
    funext (clone_actual_terminal_log_zero hΓ hβ X T _)
  have eZ : Z = fun y : Fin d→ℝ=>∏ i,G i (y i) := by
    funext y
    have (i : Fin d) : IsProbabilityMeasure (cloneOriginalTerminalKernel hΓ hβ X T (y i)) :=
      inferInstance
    change (∫ p,∏ i,B i (p i) ∂Measure.pi (fun i=>cloneOriginalTerminalKernel hΓ hβ X T (y i))) = _
    exact integral_fintype_prod_eq_prod B
  let F₁ := heatTower w₁ (fun _=>s₁) b F
  let G₁ := fun y=>∏ i,pull s₁ w₁ b F (G i) y
  obtain ⟨C',hF₁⟩ := heat_tree_control (w:=w₁) b (fun _=>s₁) hF h₁
  have hG₁ : Tame G₁ := by
    refine ⟨Finset.measurable_fun_prod _ (fun i _=>(clone_scalar_pull_tame hF (hG i).1 w₁ h₁ s₁ b).1),1,?_⟩
    intro y
    unfold G₁
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>
      clone_scalar_pull_unit_bound hF (hG i).1 (hG i).2 w₁ h₁ s₁ b y)
  have eC₁ : C₁=fun y : Fin d→ℝ=>∑ i,F₁ (y i) := by
    dsimp only [C₁]
    rw [eM]
    exact funext (clone_zero_test_private_tower hF w₁ (fun _=>s₁) h₁ b)
  have eZ₁ : Z₁=fun y : Fin d→ℝ=>∏ i,pull s₁ w₁ b F (G i) (y i) := by
    dsimp only [Z₁]
    rw [eM,eZ]
    exact funext (clone_original_private_split_read hF G (fun i=>(hG i).1) w₁ h₁ s₁ b)
  have hC₁ : cloneVecControlled ((d:ℝ)*C') C₁ := by
    rw [eC₁]
    exact clone_separable_vector_control hF₁
  have hZ₁ : Tame Z₁ := by
    rw [eZ₁]
    refine ⟨Finset.measurable_fun_prod _ (fun i _=>(clone_scalar_pull_tame hF (hG i).1 w₁ h₁ s₁ b).1.comp (measurable_pi_apply i)),1,?_⟩
    intro y
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>
      clone_scalar_pull_unit_bound hF (hG i).1 (hG i).2 w₁ h₁ s₁ b (y i))
  have hCdiag (y : ℝ) : C₁ (fun _=>y)=(d:ℝ)*F₁ y := by
    rw [eC₁]
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have hZdiag (y : ℝ) : Z₁ (fun _=>y)=G₁ y := congrFun eZ₁ (fun _=>y)
  exact clone_original_common_split_read hd hF₁ hG₁ hC₁ hZ₁ hCdiag hZdiag w₀ h₀ s₀ a x

end SK
end
end
#print axioms SK.clone_original_split_finite_predictor
