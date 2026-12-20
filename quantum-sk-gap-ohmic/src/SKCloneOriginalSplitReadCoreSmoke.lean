module
public import SKCloneGroupPhysicalSplitClosed
public import SKCloneOriginalZeroGroupHeat
public import SKClonePass12ForwardMatch
public import SKFPrefix
public import SKClonePhysicalGroupCoreSmoke

/- BEGIN EXACT SOURCE SKCloneOriginalPrivateSplitRead.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ} {A J : Type} [Fintype A] [Fintype J] {F : ℝ→ℝ} {C : ℝ}

theorem clone_scalar_pull_tame {G : ℝ→ℝ} (hF : controlledLog C F) (hG : Tame G)
    (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (s : ℝ) (l : ℕ) :
    Tame (pull s w l F G) := by
  induction l generalizing w with
  | zero => exact hG
  | succ l ih =>
    rw [pull_left]
    obtain ⟨C',hF'⟩ := heat_tree_control (w:=shiftSeq w) l (fun _=>s) hF (fun j=>hw (j+1))
    exact transport_tame hF' (hw 0) s (ih (shiftSeq w) (fun j=>hw (j+1)))

theorem clone_group_read_step_integral (U : ℕ→A→J→ℝ) (m : ℝ)
    {H B : (A→ℝ)→ℝ} {D : ℝ} (hH : cloneVecControlled D H) (hB : Measurable B) (x : A→ℝ) :
    cloneGroupReadStep U m H B x=∫ y,B y ∂cloneGroupBiasKernel U m hH x := by
  have hL : Measurable (fun z=>x+cloneWindLinear U 0 z) := by
    apply measurable_pi_lambda
    intro a
    exact measurable_const.add (light_wind (U 0 a)).1
  exact (integral_map hL.aemeasurable hB.aestronglyMeasurable).symm

theorem clone_separable_vector_control (hF : controlledLog C F) :
    cloneVecControlled ((d:ℝ)*C) (fun x : Fin d→ℝ=>∑ i,F (x i)) := by
  refine ⟨Finset.measurable_fun_sum _ (fun i _=>hF.1.comp (measurable_pi_apply i)),fun x=>?_⟩
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : Fin d,(|x i|+C) :=
      Finset.sum_le_sum (fun i _=>hF.2 (x i))
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

/-- On the genuine independent side of the original physical
split, monomial reads factor into the exact Pass12 scalar reads.
No factorization is made for the θ-tested pressure. -/
theorem clone_original_private_split_read (hF : controlledLog C F) (B : Fin d→ℝ→ℝ)
    (hB : ∀ i,Tame (B i)) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (s : ℝ) (l : ℕ)
    (x : Fin d→ℝ) :
    cloneGroupRead (fun y : Fin d→ℝ=>∑ i,F (y i)) (fun y=>∏ i,B i (y i)) l
      (clonePhysicalStaticDriver 0 (fun _=>s)) w x =
      ∏ i,pull s w l F (B i) (x i) := by
  induction l generalizing w x with
  | zero => rfl
  | succ l ih =>
    let U := clonePhysicalStaticDriver (d:=d) 0 (fun _=>s)
    let w' := shiftSeq w
    let F' := heatTower w' (fun _=>s) l F
    let B' := fun i=>pull s w' l F (B i)
    have hw' (j : ℕ) : 0≤w' j := hw (j+1)
    obtain ⟨C',hF'⟩ := heat_tree_control (w:=w') l (fun _=>s) hF hw'
    have hb' (i : Fin d) : Tame (B' i) := clone_scalar_pull_tame hF (hB i) w' hw' s l
    have hbprod : Measurable (fun x : Fin d→ℝ=>∏ i,B' i (x i)) :=
      Finset.measurable_fun_prod _ (fun i _=>(hb' i).1.comp (measurable_pi_apply i))
    have hZ : cloneGroupBackward (fun y : Fin d→ℝ=>∑ i,F (y i)) l U w' =
        fun y=>∑ i,F' (y i) :=
      funext (clone_zero_test_private_tower hF w' (fun _=>s) hw' l)
    have hR : cloneGroupRead (fun y : Fin d→ℝ=>∑ i,F (y i))
        (fun y=>∏ i,B i (y i)) l U w' = fun y=>∏ i,B' i (y i) :=
      funext (ih w' hw')
    change cloneGroupReadStep U (w 0)
      (cloneGroupBackward (fun y : Fin d→ℝ=>∑ i,F (y i)) l U w')
      (cloneGroupRead (fun y : Fin d→ℝ=>∑ i,F (y i)) (fun y=>∏ i,B i (y i)) l U w') x = _
    rw [hZ,hR,clone_group_read_step_integral U (w 0) (clone_separable_vector_control hF') hbprod x]
    have hK := clone_physical_group_private_bias_update (fun _=>s) (w 0)
      hF'.1 (fun z=>(hF'.2 z).trans_eq (add_comm _ _)) (clone_separable_vector_control hF') x
    change cloneGroupBiasKernel U (w 0) (clone_separable_vector_control hF') x=
      Measure.pi (fun i=>cloneScalarGaussianStep F' hF'.1 (w 0) s (x i)) at hK
    have hK' : cloneGroupBiasKernel U (w 0) (clone_separable_vector_control hF') x=
        Measure.pi (fun i=>spatialLaw F' (w 0) s (x i)) := by
      refine hK.trans (congrArg Measure.pi ?_)
      exact funext (fun i=>clone_pass12_spatial_kernel_exact hF' (w 0) s (x i))
    have (i : Fin d) : IsProbabilityMeasure (spatialLaw F' (w 0) s (x i)) :=
      spatial_prob hF' (w 0) s (x i)
    rw [hK',integral_fintype_prod_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [spatial_integral (hb' i).1,pull_left]

end SK
end
end
#print axioms SK.clone_original_private_split_read

/- END EXACT SOURCE SKCloneOriginalPrivateSplitRead.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalCommonSplitRead.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ} {F G : ℝ→ℝ} {C D : ℝ}

/-- Below the common physical split only the diagonal continuation
is used. Its equality with d copies of the scalar heat price is
enough; the off-diagonal joint continuation need not factor. -/
theorem clone_physical_common_bias_diagonal (hd : 0<d) (hF : controlledLog C F)
    {H : (Fin d→ℝ)→ℝ} (hH : cloneVecControlled D H)
    (hh : ∀ y,H (fun _=>y)=(d:ℝ)*F y) (r : ℕ→ℝ) (m x : ℝ) :
    cloneGroupBiasKernel (clonePhysicalStaticDriver r 0) (m/(d:ℝ)) hH (fun _=>x) =
      (cloneScalarGaussianStep F hF.1 m (r 0) x).map (fun y : ℝ=>fun _ : Fin d=>y) := by
  let U := clonePhysicalStaticDriver (d:=d) r 0
  let L (z : Unit⊕Fin d→ℝ) := (fun _ : Fin d=>x)+cloneWindLinear U 0 z
  have e (z : Unit⊕Fin d→ℝ) : L z = fun _=>x+r 0*z (.inl ()) := by
    funext i
    simp only [L,U,Pi.add_apply,clone_physical_wind_linear_exact,Pi.zero_apply,zero_mul,add_zero]
  have hc := clone_separable_vector_control (d:=d) hF
  have h (z : Unit⊕Fin d→ℝ) : H (L z)=∑ i,F (L z i) := by
    rw [e,hh]
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  refine (show cloneGroupBiasKernel U (m/(d:ℝ)) hH (fun _=>x) =
      cloneGroupBiasKernel U (m/(d:ℝ)) hc (fun _=>x) from ?_).trans
    (clone_physical_group_common_bias_update r m hd hF.1 hc x)
  change (((white (Unit⊕Fin d)).tilted (fun z=>(m/(d:ℝ))*H (L z))).map L)=
    (((white (Unit⊕Fin d)).tilted (fun z=>(m/(d:ℝ))*∑ i,F (L z i))).map L)
  simp_rw [h]

/-- On a common split prefix the actual joint conditional read
is the scalar Pass12 pull of its diagonal read, irrespective of
what the read does on unequal input biases. -/
theorem clone_original_common_split_read (hd : 0<d) (hF : controlledLog C F)
    (hG : Tame G) {H B : (Fin d→ℝ)→ℝ} (hH : cloneVecControlled D H)
    (hB : Tame B) (hVal : ∀ y,H (fun _=>y)=(d:ℝ)*F y)
    (hRead : ∀ y,B (fun _=>y)=G y)
    (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (s : ℝ) (l : ℕ) (x : ℝ) :
    cloneGroupRead H B l (clonePhysicalStaticDriver (fun _=>s) 0) (fun j=>w j/(d:ℝ))
      (fun _=>x) = pull s w l F G x := by
  induction l generalizing w x with
  | zero => exact hRead x
  | succ l ih =>
    let U := clonePhysicalStaticDriver (d:=d) (fun _=>s) 0
    let w' := shiftSeq w
    let wd := fun j=>w' j/(d:ℝ)
    let H' := cloneGroupBackward H l U wd
    let B' := cloneGroupRead H B l U wd
    let F' := heatTower w' (fun _=>s) l F
    let G' := pull s w' l F G
    have hw' (j : ℕ) : 0≤w' j := hw (j+1)
    have hwd (j : ℕ) : 0≤wd j := div_nonneg (hw' j) (Nat.cast_nonneg d)
    obtain ⟨C',hF'⟩ := heat_tree_control (w:=w') l (fun _=>s) hF hw'
    obtain ⟨D',hH'⟩ := clone_group_backward_control hH l U wd hwd
    have hB' : Tame B' := clone_group_read_tame hH hB l U wd hwd
    have hG' : Tame G' := clone_scalar_pull_tame hF hG w' hw' s l
    have hVal' (y : ℝ) : H' (fun _=>y)=(d:ℝ)*F' y :=
      clone_zero_test_common_tower hd hF hVal w' (fun _=>s) hw' l y
    have hRead' (y : ℝ) : B' (fun _=>y)=G' y := ih w' hw' y
    change cloneGroupReadStep U (w 0/(d:ℝ)) H' B' (fun _=>x)=_
    rw [clone_group_read_step_integral U (w 0/(d:ℝ)) hH' hB'.1,
      clone_physical_common_bias_diagonal hd hF' hH' hVal' (fun _=>s) (w 0) x]
    have hm : Measurable (fun y : ℝ=>fun _ : Fin d=>y) :=
      measurable_pi_lambda _ fun _=>measurable_id
    rw [integral_map hm.aemeasurable hB'.1.aestronglyMeasurable]
    simp_rw [hRead']
    rw [clone_pass12_spatial_kernel_exact hF',spatial_integral hG'.1,pull_left]

theorem clone_group_read_append {J A : Type} [Fintype J] [Fintype A]
    (U : ℕ→A→J→ℝ) (w : ℕ→ℝ) (a b : ℕ) (F B : (A→ℝ)→ℝ) :
    cloneGroupRead F B (a+b) U w =
      cloneGroupRead (cloneGroupBackward F b (fun j=>U (a+j)) (fun j=>w (a+j)))
        (cloneGroupRead F B b (fun j=>U (a+j)) (fun j=>w (a+j))) a U w := by
  induction a generalizing U w with
  | zero => simp only [zero_add,cloneGroupRead]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    change cloneGroupReadStep U (w 0) (cloneGroupBackward F (a+b) (fun j=>U (j+1)) (shiftSeq w))
      (cloneGroupRead F B (a+b) (fun j=>U (j+1)) (shiftSeq w)) = _
    rw [clone_group_tower_append _ _ a b,ih]
    have eU : (fun j=>U (a+j+1))=(fun j=>U (a+1+j)) := funext fun j=>by
      rw [show a+j+1=a+1+j by omega]
    have eW : (fun j=>w (a+j+1))=(fun j=>w (a+1+j)) := funext fun j=>by
      rw [show a+j+1=a+1+j by omega]
    dsimp only [shiftSeq]
    rw [eU,eW]
    rfl

end SK
end
end
#print axioms SK.clone_original_common_split_read
#print axioms SK.clone_group_read_append

/- END EXACT SOURCE SKCloneOriginalCommonSplitRead.lean -/

/- BEGIN EXACT SOURCE SKClonePhysicalSplitClockMatch.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

def cloneOriginalCommonWidth (β s : ℝ) (t : ℕ→ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (β^2*min s (t (j+1))-β^2*min s (t j))

def cloneOriginalPrivateWidth (β s : ℝ) (t : ℕ→ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (β^2*(t (j+1)-min s (t (j+1)))-β^2*(t j-min s (t j)))

def cloneOriginalScalarWidth (β : ℝ) (t : ℕ→ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (β^2*(t (j+1)-t j))

/-- The true covariance profiles in the finite original group
price are literally the common and independent scalar clock
increments on the two sides of an actual grid cut. -/
theorem clone_original_split_clock_widths (β s : ℝ) (t : ℕ→ℝ)
    (hm : Monotone t) (a : ℕ) (h : t a=s) :
    (∀ j<a,cloneOriginalCommonWidth β s t j=cloneOriginalScalarWidth β t j ∧
      cloneOriginalPrivateWidth β s t j=0) ∧
    (∀ j≥a,cloneOriginalCommonWidth β s t j=0 ∧
      cloneOriginalPrivateWidth β s t j=cloneOriginalScalarWidth β t j) := by
  constructor
  · intro j hj
    have h₀ : t j≤s := h ▸ hm hj.le
    have h₁ : t (j+1)≤s := h ▸ hm (Nat.succ_le_of_lt hj)
    simp only [cloneOriginalCommonWidth,cloneOriginalPrivateWidth,cloneOriginalScalarWidth,
      min_eq_right h₀,min_eq_right h₁,sub_self,mul_zero,Real.sqrt_zero,and_true]
    congr 1
    ring
  · intro j hj
    have h₀ : s≤t j := h ▸ hm hj
    have h₁ : s≤t (j+1) := h₀.trans (hm (Nat.le_succ j))
    simp only [cloneOriginalCommonWidth,cloneOriginalPrivateWidth,cloneOriginalScalarWidth,
      min_eq_left h₀,min_eq_left h₁,sub_self,Real.sqrt_zero,true_and]
    congr 1
    ring

/-- In the final mass-one cell, all static fields really vanish;
the remaining physical increment is the already checked dynamic
half-self term. -/
theorem clone_original_final_static_width_zero (β s : ℝ) (k : ℕ) (t : ℕ→ℝ)
    (h : t (k+1)=t k) :
    cloneOriginalCommonWidth β s t k=0 ∧ cloneOriginalPrivateWidth β s t k=0 := by
  simp only [cloneOriginalCommonWidth,cloneOriginalPrivateWidth,h,sub_self,Real.sqrt_zero,and_self]

end SK
end
end
#print axioms SK.clone_original_split_clock_widths
#print axioms SK.clone_original_final_static_width_zero

/- END EXACT SOURCE SKClonePhysicalSplitClockMatch.lean -/
