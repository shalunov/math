module
public import SKTUniformTangent

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable {σ ε R K L Y J : ℝ}

def priceLine (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) :=
  fun t => continuumNum Γ β X (pointMove α u t)

def priceRate (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) :=
  derivWithin (priceLine Γ β X α u) (Set.Icc (0:ℝ) 1) 0

theorem mesh_secant_limit [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (j : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => (meshLine Γ β X α u k t - meshLine Γ β X α u k 0)/t)
      atTop (𝓝 ((priceLine Γ β X α u t - priceLine Γ β X α u 0)/t)) :=
  ((mesh_line_limit hg hb X u j).sub (mesh_line_limit hg hb X u ⟨le_rfl,zero_le_one⟩)).div_const _

theorem continuum_first_variation [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) :
    HasDerivWithinAt (priceLine Γ β X α u) (priceRate Γ β X α u) (Set.Icc (0:ℝ) 1) 0 := by
  obtain ⟨r,_,l,w,e⟩ := (isCompact_Icc (a:=-β^2) (b:=β^2)).tendsto_subseq
    (x:=meshClock Γ β X α u) (fun n => abs_le.mp (mesh_clock_limit_bound hg hb X u n))
  have i : HasDerivWithinAt (priceLine Γ β X α u) r (Set.Icc (0:ℝ) 1) 0 := by
    rw [segment_slope_iff,Metric.tendsto_nhds]
    intro ε h
    obtain ⟨δ,p,j,o⟩ := uniform_tangent (α:=α) hg hb X u (half_pos h)
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds p)] with t ht y
    change 0<t at ht
    rw [Real.dist_eq]
    have m := (mesh_secant_limit (α:=α) hg hb X u (t:=t) ⟨ht.le,y.le.trans j⟩).comp w.tendsto_atTop
    exact lt_of_le_of_lt (le_of_tendsto (m.sub e).abs
      ((w.tendsto_atTop.eventually o).mono fun _ v => v t ⟨ht,y.le⟩)) (half_lt_self h)
  unfold priceRate
  rw [i.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl,zero_le_one⟩)]
  exact i

theorem mesh_clock_converges [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) :
    Tendsto (meshClock Γ β X α u) atTop (𝓝 (priceRate Γ β X α u)) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  have l := segment_slope_iff.mp (continuum_first_variation (α:=α) hg hb X u)
  obtain ⟨δ,p,j,o⟩ := uniform_tangent (α:=α) hg hb X u (show 0<ε/3 by positivity)
  obtain ⟨t,a,b,c⟩ := (((Metric.tendsto_nhds.mp l) (ε/3) (by positivity)).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)))).exists
  have m := mesh_secant_limit (α:=α) hg hb X u (t:=t) ⟨b.le,c.le.trans j⟩
  filter_upwards [o,Metric.tendsto_nhds.mp m (ε/3) (by positivity)] with k v i
  have w := v t ⟨b,c.le⟩
  rw [Real.dist_eq] at a i ⊢
  rw [abs_lt] at a i ⊢
  rw [abs_le] at w
  constructor <;> linarith

-- REPORTS
end SK
end
end
#check SK.mesh_secant_limit
#print axioms SK.mesh_secant_limit
#check SK.continuum_first_variation
#print axioms SK.continuum_first_variation
#check SK.mesh_clock_converges
#print axioms SK.mesh_clock_converges
