module
public import SKTClockCompact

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


open ScalarCascade
variable {S T : ℝ → ℝ}

theorem pair_unique [IsProbabilityMeasure α] (hb : 0 < β) (h : ∀ᵐ y ∂α, 0 ≤ y.val)
    (c : Continuous S) (d : Continuous T)
    (e : ∀ u : ↥Band, clockPair β α S u = clockPair β α T u) :
    Set.EqOn S T (Set.Icc (0:ℝ) 1) := by
  let a := ∫ y, scalarPotential S y.val ∂α
  let b := ∫ y, scalarPotential T y.val ∂α
  have j (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      scalarPotential S t - a = scalarPotential T t - b := by
    let u : ↥Band := ⟨t,by linarith [ht.1],ht.2.le⟩
    have g := e u
    unfold clockPair at g
    have y := mul_left_cancel₀ (by positivity : β^2/2 ≠ 0) g
    exact (transport_cost (u:=u) h c ht.1.le).symm.trans
      (by rw [y];exact transport_cost (u:=u) h d ht.1.le)
  rw [← closure_Ioo zero_ne_one]
  apply Set.EqOn.closure _ c d
  intro t ht
  have v : (fun y => scalarPotential S y-a) =ᶠ[𝓝 t] (fun y => scalarPotential T y-b) :=
    (isOpen_Ioo.eventually_mem ht).mono j
  have w := v.deriv_eq
  rw [((potential_deriv c t).sub_const a).deriv,((potential_deriv d t).sub_const b).deriv] at w
  linarith

theorem clock_ae {φ : ℕ → ℕ}
    (p : ∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto
        (fun n => meshWeight Γ β X α (φ n) (clockIndex (φ n) t)) atTop (𝓝 (S t))) :
    ∀ᵐ t ∂clock, Tendsto (fun n => meshWeight Γ β X α (φ n) (clockIndex (φ n) t))
        atTop (𝓝 (S t)) := by
  rw [clock,← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ico).mono p

theorem clock_exists [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (h : ∀ᵐ y ∂α, 0 ≤ y.val) :
    ∃ S : ℝ → ℝ, Continuous S ∧ (∀ t, S t ∈ Set.Icc (0:ℝ) 1) ∧ S 0 = 0 ∧
      ∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto (fun k => meshWeight Γ β X α k (clockIndex k t))
        atTop (𝓝 (S t)) := by
  obtain ⟨φ,S,p,c,b,l⟩ := compact_clock (α:=α) hg hb X tendsto_id
  refine ⟨S,c,b,tendsto_nhds_unique (l _ ⟨le_rfl,zero_lt_one⟩)
    ((mesh_zero_clock hg hb X).comp p.tendsto_atTop),fun t ht => ?_⟩
  rw [Metric.tendsto_atTop]
  by_contra! g
  obtain ⟨ε,v,r⟩ := g
  choose ψ m w using r
  have j : Tendsto ψ atTop atTop := tendsto_atTop_mono m tendsto_id
  obtain ⟨κ,T,y,d,_,a⟩ := compact_clock (α:=α) hg hb X j
  have i := pair_unique hb h c d (fun u =>
    (price_clock_pair hg hb X p.tendsto_atTop (clock_ae l) u).symm.trans
      (price_clock_pair hg hb X (j.comp y.tendsto_atTop) (clock_ae a) u))
  have z := a t ht
  rw [← i (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)] at z
  obtain ⟨n,o⟩ := (Metric.tendsto_nhds.mp z ε v).exists
  exact (w (κ n)).not_gt o

-- REPORTS
end SK
end
end
#check SK.pair_unique
#print axioms SK.pair_unique
#check SK.clock_ae
#print axioms SK.clock_ae
#check SK.clock_exists
#print axioms SK.clock_exists
