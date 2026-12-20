module
public import SKReplicaReflectLimitTest
public import SKCloneJointPinTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

inductive CloneReflectSide
| forward
| reflected
| cross
deriving DecidableEq

instance : Fintype CloneReflectSide :=
  ⟨{.forward,.reflected,.cross},fun x=>by cases x <;> simp⟩

variable {I : Type*} [Fintype I]

def cloneReflectMass (b : I→ℝ) : ℝ := ∑ p : I×I, |b p.1*b p.2|

def cloneReflectTest (b : I→ℝ) (x : (CloneReflectSide × (I×I))→ℝ) : ℝ :=
  negativePartReal (reflectPanelQuad b (fun p=>x (.forward,p))) *
    negativePartReal (reflectPanelQuad b (fun p=>x (.reflected,p))) *
    reflectPanelQuad b (fun p=>x (.cross,p))

theorem clone_reflect_quad_sum (b : I→ℝ) (x : I×I→ℝ) :
    reflectPanelQuad b x=∑ p : I×I,b p.1*b p.2*x p := by
  unfold reflectPanelQuad
  exact (Fintype.sum_prod_type (fun p : I×I=>b p.1*b p.2*x p)).symm

theorem clone_reflect_quad_cap (b : I→ℝ) (x : I×I→ℝ) (hx : ∀ p,|x p|≤1) :
    |reflectPanelQuad b x|≤cloneReflectMass b := by
  rw [clone_reflect_quad_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun p _=>?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx p)

theorem clone_reflect_quad_lip (b : I→ℝ) (x y : I×I→ℝ) :
    |reflectPanelQuad b x-reflectPanelQuad b y| ≤ cloneReflectMass b*∑ p,|x p-y p| := by
  rw [clone_reflect_quad_sum,clone_reflect_quad_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun p _=>?_))
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun q (_ : q∈Finset.univ)=>abs_nonneg (b q.1*b q.2)) (Finset.mem_univ p))
    (abs_nonneg _)

theorem clone_reflect_negpart_cap (x : ℝ) : |negativePartReal x|≤|x| := by
  rw [negativePartReal,abs_of_nonneg (le_max_left ..)]
  exact max_le (abs_nonneg _) (neg_le_abs _)

theorem clone_reflect_negpart_lip (x y : ℝ) :
    |negativePartReal x-negativePartReal y|≤|x-y| := by
  simpa only [negativePartReal,max_comm 0 (-x),max_comm 0 (-y),neg_sub_neg,abs_sub_comm] using abs_max_sub_max_le_abs (-x) (-y) 0

theorem clone_reflect_test_cont (b : I→ℝ) : Continuous (cloneReflectTest b) := by
  have he (s : CloneReflectSide) : Continuous (fun x : (CloneReflectSide×(I×I)→ℝ)=>
    reflectPanelQuad b (fun p=>x (s,p))) := by
    unfold reflectPanelQuad
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
      continuous_const.mul (continuous_apply (s,i,j))))
  unfold cloneReflectTest negativePartReal
  exact ((continuous_const.max (he _).neg).mul (continuous_const.max (he _).neg)).mul (he _)

theorem clone_reflect_test_cap (b : I→ℝ) (x : CloneReflectSide×(I×I)→ℝ) (hx : ∀ p,|x p|≤1) :
    |cloneReflectTest b x|≤(cloneReflectMass b)^3 := by
  unfold cloneReflectTest
  simp only [abs_mul]
  have h₁ (s : CloneReflectSide) : |reflectPanelQuad b (fun p=>x (s,p))|≤cloneReflectMass b :=
    clone_reflect_quad_cap b _ (fun _=>hx _)
  have ha (s : CloneReflectSide) : |negativePartReal (reflectPanelQuad b (fun p=>x (s,p)))|≤
      cloneReflectMass b := (clone_reflect_negpart_cap _).trans (h₁ s)
  have hq := mul_le_mul (ha .forward) (ha .reflected) (abs_nonneg _)
    ((abs_nonneg _).trans (ha .forward))
  have h := mul_le_mul hq (h₁ .cross) (abs_nonneg _) (by
    unfold cloneReflectMass;exact mul_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
      (Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
  simpa only [pow_succ,pow_zero,one_mul] using h

private theorem clone_reflect_product_modulus {A B C A' B' C' M : ℝ} (hM : 0≤M)
    (hA : |A|≤M) (hB : |B|≤M) (hB' : |B'|≤M) (hC' : |C'|≤M) :
    |A*B*C-A'*B'*C'|≤M^2*(|A-A'|+|B-B'|+|C-C'|) := by
  have e : A*B*C-A'*B'*C' =
      A*B*(C-C')+A*(B-B')*C'+(A-A')*B'*C' := by ring
  rw [e]
  refine (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl) |>.trans ?_
  simp only [abs_mul]
  have h1 : |A| * |B| * |C-C'|≤M*M* |C-C'| :=
    mul_le_mul_of_nonneg_right (mul_le_mul hA hB (abs_nonneg _) hM) (abs_nonneg _)
  have h2 : |A| * |B-B'| * |C'|≤M*M* |B-B'| := calc
    _ = |A| * |C'| * |B-B'| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hA hC' (abs_nonneg _) hM) (abs_nonneg _)
  have h3 : |A-A'| * |B'| * |C'|≤M*M* |A-A'| := calc
    _ = |B'| * |C'| * |A-A'| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hB' hC' (abs_nonneg _) hM) (abs_nonneg _)
  nlinarith only [h1,h2,h3]

/-- Quantitative continuity for the exact joint (forward witness,
reflected witness, cross Gram) pin test, with arbitrary finite list
and signed real coefficients. -/
theorem clone_reflect_test_lip (b : I→ℝ) (x y : CloneReflectSide×(I×I)→ℝ)
    (hx : ∀ p,|x p|≤1) (hy : ∀ p,|y p|≤1) :
    |cloneReflectTest b x-cloneReflectTest b y|≤
      (cloneReflectMass b)^3*∑ p,|x p-y p| := by
  let C := cloneReflectMass b
  have hn : 0≤C := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let X s := reflectPanelQuad b (fun p=>x (s,p))
  let Y s := reflectPanelQuad b (fun p=>y (s,p))
  let S s := ∑ p : I×I,|x (s,p)-y (s,p)|
  have hX s : |X s|≤C := clone_reflect_quad_cap b _ (fun _=>hx _)
  have hY s : |Y s|≤C := clone_reflect_quad_cap b _ (fun _=>hy _)
  have hQ s : |X s-Y s|≤C*S s := clone_reflect_quad_lip b _ _
  have hN s : |negativePartReal (X s)-negativePartReal (Y s)|≤C*S s :=
    (clone_reflect_negpart_lip _ _).trans (hQ s)
  change |negativePartReal (X .forward)*negativePartReal (X .reflected)*X .cross-
    negativePartReal (Y .forward)*negativePartReal (Y .reflected)*Y .cross|≤_
  refine (clone_reflect_product_modulus hn
    ((clone_reflect_negpart_cap _).trans (hX .forward))
    ((clone_reflect_negpart_cap _).trans (hX .reflected))
    ((clone_reflect_negpart_cap _).trans (hY .reflected))
    (hY .cross)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hN .forward) (hN .reflected))
    (hQ .cross)) (sq_nonneg C)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  change _ = C^3*∑ s,S s
  have hu : (Finset.univ : Finset CloneReflectSide) = {.forward,.reflected,.cross} := by
    ext s;cases s <;> simp
  rw [hu]
  simp
  ring

end SK
end
end
#print axioms SK.clone_reflect_test_cont
#print axioms SK.clone_reflect_test_cap
#print axioms SK.clone_reflect_test_lip
