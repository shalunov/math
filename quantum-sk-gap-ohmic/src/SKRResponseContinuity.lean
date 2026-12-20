module
public import SKRResponseExtension

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {θ : ℝ}
variable {A : ι → Fin l → ℝ} {B : κ → Fin l → ℝ} {U V : Fin l → ℝ}

theorem gram_difference [NeZero l] (x y : ResponsePanel l) :
    gramReading x - gramReading y ≤ panelCost x y := by
  rw [sub_le_comm]
  unfold gramReading
  refine le_csInf (s:=responseCone y) ⟨1,Or.inl rfl⟩ ?_
  rintro a (rfl|⟨n,A,W,b,rfl⟩)
  · have h : 0 ≤ panelCost x y := by unfold panelCost; positivity
    exact (sub_le_self _ h).trans (abs_le.mp (gram_reading_cap x)).2
  have h : gramReading x ≤ responseAverage A W + panelCost x (rawGram A,W) :=
    csInf_le ⟨-1,cone_low x⟩ (Or.inr ⟨n,A,W,b,rfl⟩)
  change gramReading x - _ ≤ _
  linarith [cost_triangle x y (rawGram A,W)]

theorem gram_continuous [NeZero l] : Continuous (gramReading (l:=l)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun y => panelCost y x) := by unfold panelCost; fun_prop
  have t := h.tendsto x
  rw [show panelCost x x = 0 by simp [panelCost]] at t
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ t
  intro y
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨gram_difference _ _,by simpa only [panelCost,dist_comm x.2,dist_comm x.1] using gram_difference x y⟩

def drawLoad (β : ℝ) (z : BathDraw n m l) (i : Fin n) (p : Fin l) :=
  fullLoad β (z p) i

def drawTest (β : ℝ) (F : (Fin m → Rail (n+1)) → ℝ) (z : BathDraw n m l) (p : Fin l) :=
  F (readMany m (stitch β) (z p))

theorem draw_score (β : ℝ) (z : BathDraw n m l) (g : Fin n → ℝ) (p : Fin l) :
    gScore (selfHalf (drawLoad β z)) (drawLoad β z) 1 (renorm 1) g p =
      many (rowAction β g) (z p) := by
  rw [gScore,selfHalf,many]
  simp only [Pi.one_apply,renorm,one_pow,one_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show ∑ j, rowAction β g (z p j) = ∑ i, g i * drawLoad β z i p by
    simp only [rowAction,drawLoad,fullLoad,Finset.mul_sum]; rw [Finset.sum_comm]]
  ring

theorem draw_exact [NeZero l] (β : ℝ) (z : BathDraw n m l)
    {F : (Fin m → Rail (n+1)) → ℝ} (b : ∀ p, |F p| ≤ 1) :
    (∫ g, physicalBatch β g F z ∂white (Fin n)) =
      gramReading (rawGram (drawLoad β z), drawTest β F z) := by
  rw [gram_reading_exact (U:=drawTest β F z) (drawLoad β z) (fun _ => b _)]
  unfold responseAverage
  apply integral_congr_ae
  filter_upwards with g
  simp only [physicalBatch,drawRatio,drawMeanOf,gAvg,expoE,expoZ,drawTest,flat_integral,draw_score]

-- REPORTS
end SK
end
end
#check SK.gram_difference
#print axioms SK.gram_difference
#check SK.gram_continuous
#print axioms SK.gram_continuous
#check SK.draw_score
#print axioms SK.draw_score
#check SK.draw_exact
#print axioms SK.draw_exact
