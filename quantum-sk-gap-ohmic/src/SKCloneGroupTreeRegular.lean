module
public import SKCloneGroupTreeLight
public import SKTMassBudget
public import SKTCostStep

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {J V : Type} [Fintype J] [Fintype V]

private theorem clone_log_draw_mono {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {f g : P→ℝ} (hf : lightLog μ f) (hg : lightLog μ g) {w : ℝ} (hw : 0≤w)
    (h : ∀ z,f z≤g z) : logDraw μ w f≤logDraw μ w g := by
  by_cases h₀ : w=0
  · simpa only [logDraw,h₀,if_true] using integral_mono (light_int hf) (light_int hg) h
  simp only [logDraw,h₀,if_false]
  apply div_le_div_of_nonneg_right _ hw
  apply Real.log_le_log (integral_exp_pos (hf.2 w))
  exact integral_mono (hf.2 w) (hg.2 w) (fun z=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h z) hw))

def cloneGroupLogStep (U : ℕ→V→J→ℝ) (w : ℝ) (F : (V→ℝ)→ℝ)
    (x : V→ℝ) : ℝ :=
  logDraw (white J) w (fun z=>F (x+cloneWindLinear U 0 z))

theorem clone_group_log_step_control (U : ℕ→V→J→ℝ) {w C : ℝ}
    (hw : 0≤w) {F : (V→ℝ)→ℝ} (hF : cloneVecControlled C F) :
    ∃ C',cloneVecControlled C' (cloneGroupLogStep U w F) := by
  let g : (J→ℝ)→ℝ := fun z=>∑ v,|cloneWindLinear U 0 z v|
  have hg : lightLog (white J) g := by
    apply light_sum
    intro v
    apply light_dom (B:=0) (light_wind (U 0 v)) ((light_wind (U 0 v)).1.abs)
    intro z
    simp
  have hng : lightLog (white J) (fun z=>-g z) :=
    light_dom (B:=0) hg hg.1.neg (fun z=>by simp)
  refine ⟨C+|logDraw (white J) w g|+|logDraw (white J) w (fun z=>-g z)|,?_,?_⟩
  · have hm : Measurable (fun p : (V→ℝ)×(J→ℝ)=>F (p.1+cloneWindLinear U 0 p.2)) := by
      apply hF.1.comp
      apply measurable_pi_lambda
      intro v
      exact ((measurable_pi_apply v).comp measurable_fst).add
        ((light_wind (U 0 v)).1.comp measurable_snd)
    change Measurable (fun x=>logDraw (white J) w (fun z=>F (x+cloneWindLinear U 0 z)))
    unfold logDraw
    split_ifs
    · exact hm.stronglyMeasurable.integral_prod_right.measurable
    · exact (((measurable_const.mul hm).exp.stronglyMeasurable.integral_prod_right).measurable.log).div_const _
  · intro x
    let D := (∑ v,|x v|)+C
    have hd (z : J→ℝ) : |F (x+cloneWindLinear U 0 z)|≤D+g z := by
      refine (hF.2 _).trans ?_
      have h : ∑ v,|(x+cloneWindLinear U 0 z) v| ≤ ∑ v,(|x v|+|cloneWindLinear U 0 z v|) :=
        Finset.sum_le_sum fun v _=>abs_add_le _ _
      rw [Finset.sum_add_distrib] at h
      dsimp only [D,g]
      linarith only [h]
    have hf := clone_group_linear_step_light U 0 hF x
    have hup := clone_log_draw_mono hf (light_add hg (light_const _ D)) hw
      (fun z=>(le_abs_self _).trans ((hd z).trans_eq (add_comm _ _)))
    have hlo := clone_log_draw_mono (light_add hng (light_const _ (-D))) hf hw
      (fun z=>by linarith only [(neg_abs_le (F (x+cloneWindLinear U 0 z))),hd z])
    rw [shift_draw hg] at hup
    rw [shift_draw hng] at hlo
    change |logDraw (white J) w (fun z=>F (x+cloneWindLinear U 0 z))|≤_
    rw [abs_le]
    constructor <;> linarith only [hup,hlo,le_abs_self (logDraw (white J) w g),
      neg_abs_le (logDraw (white J) w (fun z=>-g z)),abs_nonneg (logDraw (white J) w g),
      abs_nonneg (logDraw (white J) w (fun z=>-g z))]

def cloneGroupBackward (F : (V→ℝ)→ℝ) :
    ℕ→(ℕ→V→J→ℝ)→(ℕ→ℝ)→(V→ℝ)→ℝ
  | 0,_,_ => F
  | k+1,U,w => cloneGroupLogStep U (w 0)
      (cloneGroupBackward F k (fun j=>U (j+1)) (shiftSeq w))

theorem clone_group_backward_control {F : (V→ℝ)→ℝ} {C : ℝ}
    (hF : cloneVecControlled C F) (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ)
    (hw : ∀ j,0≤w j) : ∃ C',cloneVecControlled C' (cloneGroupBackward F l U w) := by
  induction l generalizing U w with
  | zero => exact ⟨C,hF⟩
  | succ l ih =>
    obtain ⟨C',h⟩ := ih (fun j=>U (j+1)) (shiftSeq w) (fun j=>hw (j+1))
    exact clone_group_log_step_control U (hw 0) h

/-- Genuine finite competitor with an arbitrary vector-valued site
state and a coupled terminal test. Old scalar cost maximization is
reused unchanged, since its driving scalar compensation is
independent of the number of physical clone coordinates. -/
theorem clone_group_regular_tree {F : (V→ℝ)→ℝ} {C : ℝ} (n l : ℕ)
    (hF : cloneVecControlled C F) (U : ℕ→V→J→ℝ) (w y : ℕ→ℝ)
    (A : ℕ→ℕ) (q : ∀ j,0≤w j) (u : ∀ j,w j≤1) (a : ∀ j,w j≤w (j+1))
    (v : ∀ j,0<A j) (o : ∀ j,w j=0→A j=1) {p : ℝ} (hp : 0≤p) (hb : p≤w 0) :
    ∃ m : ℕ,0<m ∧ ∃ c : LeafCode m,
      (∑ j ∈ Finset.range l,y j*drawMean (A j))≤costAvg l c y ∧
      ∀ x : Fin n→V→ℝ,logCap (white ((Fin n×J)×Wind m l)) p
        (cloneGroupTreeNum (cloneWindLinear U) F c x)
        ((∑ i,cloneGroupBackward F l U w (x i))+
          ∑ j ∈ Finset.range l,Real.log (A j)/w j) := by
  induction l generalizing U w y A p with
  | zero =>
    refine ⟨1,by decide,fun _ _=>0,?_,fun x=>?_⟩
    · simp [costAvg,treeCost,logPool,trailSum]
    · have he : cloneGroupTreeNum (l:=0) (cloneWindLinear U) F (fun _ _=>0 : LeafCode 1) x =
          (fun _=>∑ i,F (x i)) := by
        funext z
        simp [cloneGroupTreeNum,cloneGroupTrail,logPool]
      rw [he]
      simpa [cloneGroupBackward] using log_const_cap (white ((Fin n×J)×Wind 1 0)) p (∑ i,F (x i))
  | succ l ih =>
    obtain ⟨m,hm,c,hc,hPrev⟩ := ih (fun j=>U (j+1)) (shiftSeq w) (shiftSeq y)
      (fun j=>A (j+1)) (fun j=>q _) (fun j=>u _) (fun j=>a _) (fun j=>v _) (fun j=>o _)
      (q 0) (a 0)
    let _ : NeZero m := ⟨hm.ne'⟩
    let _ : NeZero (A 0) := ⟨(v 0).ne'⟩
    refine ⟨A 0*m,Nat.mul_pos (v 0) hm,graftCode (A 0) c,?_,fun x=>?_⟩
    · rw [Finset.sum_range_succ',add_comm]
      exact (add_le_add le_rfl hc).trans (cost_increment c y l)
    let G := cloneGroupBackward F l (fun j=>U (j+1)) (shiftSeq w)
    obtain ⟨C',hG⟩ := clone_group_backward_control hF l (fun j=>U (j+1)) (shiftSeq w) (fun j=>q _)
    rw [cloneGroupBackward,Finset.sum_range_succ',← add_assoc]
    exact clone_group_num_tree_step (cloneWindLinear U) F G c x hp hb (u 0) (o 0)
      (fun i=>clone_group_linear_step_light U 0 hG (x i))
      (clone_group_linear_move_light U hF c x) hPrev

end SK
end
end
#print axioms SK.clone_group_regular_tree
