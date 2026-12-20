module
public import SKCloneGroupTreeGraft

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n m l : ℕ} {J V : Type} [Fintype J] [Fintype V]

def cloneWindLinear (U : ℕ→V→J→ℝ) (k : ℕ) (z : J→ℝ) (v : V) : ℝ :=
  ∑ j,U k v j*z j

def cloneVecControlled (C : ℝ) (F : (V→ℝ)→ℝ) : Prop :=
  Measurable F ∧ ∀ x, |F x|≤(∑ v,|x v|)+C

private theorem clone_light_absolute {P : Type} [MeasurableSpace P] {μ : Measure P}
    {F : P→ℝ} (h : lightLog μ F) : lightLog μ (fun x=>|F x|) := by
  apply light_dom (B:=0) h h.1.abs
  intro x
  simp

theorem clone_group_linear_step_light (U : ℕ→V→J→ℝ) (k : ℕ) {F : (V→ℝ)→ℝ}
    {C : ℝ} (hF : cloneVecControlled C F) (x : V→ℝ) :
    lightLog (white J) (fun z=>F (x+cloneWindLinear U k z)) := by
  let c (v : V) (z : J→ℝ) := x v+cloneWindLinear U k z v
  have hc (v : V) : lightLog (white J) (c v) :=
    light_add (light_const _ (x v)) (light_wind (U k v))
  have hw : lightLog (white J) (fun z=>∑ v,|c v z|) :=
    light_sum (fun v=>clone_light_absolute (hc v))
  exact light_dom (B:=C) hw
    (hF.1.comp (measurable_pi_lambda _ fun v=>(hc v).1))
    (fun z=>by
      have hnonneg : 0≤∑ v,|c v z| := Finset.sum_nonneg fun _ _=>abs_nonneg _
      rw [abs_of_nonneg hnonneg]
      exact hF.2 _)

theorem clone_group_linear_move_light [NeZero m] (U : ℕ→V→J→ℝ)
    {F : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F) (c : LeafCode m)
    (x : Fin n→V→ℝ) :
    lightLog ((Measure.pi (fun _ : Fin n=>white J)).prod
      (white ((Fin n×J)×Wind m l))) (cloneGroupTreeMove (cloneWindLinear U) F c x) := by
  let μ := Measure.pi (fun _ : Fin n=>white J)
  let ν := white ((Fin n×J)×Wind m l)
  unfold cloneGroupTreeMove cloneGroupTreeNum
  apply light_pool
  intro j
  apply light_sum
  intro i
  let t (v : V) (z : (Fin n→J→ℝ)×((Fin n×J)×Wind m l→ℝ)) :=
    (x i + cloneWindLinear U 0 (z.1 i) +
      cloneGroupTrail (fun k=>cloneWindLinear U (k+1)) c
        (fun w=>z.2 ((i,w.1),w.2)) j) v
  have ht (v : V) : lightLog (μ.prod ν) (t v) := by
    have hEval : MeasurePreserving (fun z : (Fin n→J→ℝ)×((Fin n×J)×Wind m l→ℝ)=>z.1 i)
        (μ.prod ν) (white J) := (measurePreserving_eval (fun _ : Fin n=>white J) i).comp
          (measurePreserving_fst (μ:=μ) (ν:=ν))
    have hLinear : lightLog (white J) (fun z=>cloneWindLinear U 0 z v) :=
      light_wind (U 0 v)
    have h₀ := light_pull (f:=fun z : J→ℝ=>cloneWindLinear U 0 z v)
      (u:=fun z : (Fin n→J→ℝ)×((Fin n×J)×Wind m l→ℝ)=>z.1 i) hEval hLinear
    have h₁ : lightLog ν (fun z=>cloneGroupTrail
      (fun k=>cloneWindLinear U (k+1)) c (fun w=>z ((i,w.1),w.2)) j v) := by
      simp only [cloneGroupTrail,Finset.sum_apply,cloneWindLinear]
      apply light_sum
      intro k
      apply light_sum
      intro r
      exact light_draw ((i,r),(k,leafCut c j (k.val+1))) (U (k+1) v r)
    have htail := light_pull (u:=Prod.snd)
      (measurePreserving_snd (μ:=μ) (ν:=ν)) h₁
    exact light_add (light_add (light_const _ (x i v)) h₀) htail
  have hDom : lightLog (μ.prod ν) (fun z=>∑ v,|t v z|) :=
    light_sum (fun v=>clone_light_absolute (ht v))
  exact light_dom (B:=C) hDom
    (hF.1.comp (measurable_pi_lambda _ fun v=>(ht v).1))
    (fun z=>by
      have hnonneg : 0≤∑ v,|t v z| := Finset.sum_nonneg fun _ _=>abs_nonneg _
      rw [abs_of_nonneg hnonneg]
      exact hF.2 _)

end SK
end
end
#print axioms SK.clone_group_linear_step_light
#print axioms SK.clone_group_linear_move_light
