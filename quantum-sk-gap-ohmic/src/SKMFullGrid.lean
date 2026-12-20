module
public import SKMUniformClip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}
variable {H : P → ℝ} {J : ℝ → P → ℝ} {Y : ℕ → ℝ → P → ℝ} {b : ℝ}

theorem fixed_clip_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) {z : ↥Band}
    (v : AdmissibleTop hb D (overlapMarginal ρ) z)
    (k : ℕ) (r : ℕ → ℝ) (a : majorMark μ H) (h : belowMark H F) (n : ℕ) :
    Tendsto (markedGrid ρ k (meshIndex k z) r μ (clippedMark n F)) atTop
      (𝓝 (heatTower (slabMass (overlapMarginal ρ) k) r (meshIndex k z) (logBranch μ 1 (clippedMark n F)) 0)) := by
  have u := clip_control h n
  let G := clippedMark n F
  have m : boundedBranch (2*n) (fun y p => G y p + -(n:ℝ)) := by
    refine ⟨u.1.add measurable_const,fun y p => ?_⟩
    have j : |G y p| ≤ n := (clip_le n _).2
    exact ⟨by linarith [(abs_le.mp j).2],by linarith [(abs_le.mp j).1]⟩
  have e : logBranch μ 1 (fun y p => G y p + -(n:ℝ)) =
      fun y => logBranch μ 1 G y + -(n:ℝ) := funext (mark_shift a u _ _)
  have w := bounded_grid hg hb s v k r μ m
  rw [e,tower_shift (w:=slabMass (overlapMarginal ρ) k) (f:=logBranch μ 1 G) (fun _ => measureReal_nonneg) (log_control a u zero_le_one)] at w
  have j := w.sub_const (-(n:ℝ))
  rw [add_sub_cancel_right] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact (congrArg (· - -(n:ℝ)) (grid_move a u (-(n:ℝ)) ρ k (meshIndex k z) r (m:=m))).trans
    (add_sub_cancel_right ..)

theorem full_mark_grid (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) {z : ↥Band}
    (v : AdmissibleTop hb D (overlapMarginal ρ) z)
    (k : ℕ) (r : ℕ → ℝ) (a : majorMark μ H) (h : belowMark H F) :
    Tendsto (markedGrid ρ k (meshIndex k z) r μ F) atTop
      (𝓝 (heatTower (slabMass (overlapMarginal ρ) k) r (meshIndex k z) (logBranch μ 1 F) 0)) := by
  let l := meshIndex k z
  let U := fun f => heatTower (slabMass (overlapMarginal ρ) k) r l (logBranch μ 1 f) 0
  have y := clipped_heat a h (w:=slabMass (overlapMarginal ρ) k) (fun _ => measureReal_nonneg) r l
  have w := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (batchBill l r μ H)
  rw [zero_mul] at w
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have po : 0 < ε/3 := by positivity
  obtain ⟨n,b,c⟩ := ((w.eventually (gt_mem_nhds po)).and
    (Metric.tendsto_nhds.mp y _ po)).exists
  filter_upwards [eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp (fixed_clip_limit hg hb s v k r a h n) _ po] with m hm j
  have : NeZero m := ⟨hm.ne'⟩
  have i := (grid_clip_error (m:=m) a h n ρ k l r).trans_lt (show _ < ε/3 from b)
  let x := fun f => markedGrid ρ k l r μ f m
  change dist (x F) (U F) < ε
  rw [← Real.dist_eq] at i
  exact (dist_triangle (x F) (x (clippedMark n F)) (U F)).trans_lt
    ((add_lt_add i ((dist_triangle _ (U (clippedMark n F)) _).trans_lt (add_lt_add j c))).trans_eq
      (by ring))

-- REPORTS
end SK
end
end
#check SK.fixed_clip_limit
#print axioms SK.fixed_clip_limit
#check SK.full_mark_grid
#print axioms SK.full_mark_grid
