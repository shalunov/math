module
public import SKFWeakTime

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


def localLimit (U : ℕ → ℝ → ℝ) (F : ℝ → ℝ) :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → ℝ) (y : ℝ),
    Tendsto x atTop (𝓝 y) → Tendsto (fun n => U (k n) (x n)) atTop (𝓝 (F y))

variable {U : ℕ → ℝ → ℝ} {Z : ℕ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}

theorem local_uniform (a : localLimit U F) (h : Continuous F) {K : Set ℝ}
    (c : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |U n x - F x| ≤ ε := by
  by_contra b
  rw [not_eventually,frequently_atTop'] at b
  push Not at b
  choose k m x v e using b
  obtain ⟨y,_,l,w,t⟩ := c.tendsto_subseq v
  have j : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (m n).le) tendsto_id
  have z := a (k ∘ l) (j.comp w.tendsto_atTop) _ y t
  have o := (z.sub ((h.tendsto y).comp t)).abs
  rw [sub_self,abs_zero] at o
  obtain ⟨n,r⟩ := (o.eventually_lt_const p).exists
  exact (e (l n)).not_ge r.le

theorem localized_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : Measurable F)
    (b : ∀ x, |F x| ≤ 2) {K : Set ℝ} (h : MeasurableSet K) {ε : ℝ} (p : 0 < ε)
    (e : ∀ x ∈ K, |F x| ≤ ε) :
    |∫ x, F x ∂μ| ≤ ε + μ.real Kᶜ * 2 := by
  let G := Kᶜ.indicator (fun _ => (2:ℝ))
  have v : Integrable G μ := (integrable_const _).indicator h.compl
  have j := integral_mono (tame_int (μ:=μ) (f:=F) ⟨m,2,b⟩).abs
    ((integrable_const ε).add v) (fun x => by
      by_cases y : x ∈ K
      · simpa [G,y] using e x y
      simpa [G,y] using (b x).trans (le_add_of_nonneg_left p.le))
  apply abs_integral_le_integral_abs.trans
  simp only [Pi.add_apply] at j
  rw [integral_add (integrable_const _) v,integral_const,probReal_univ,one_smul,
    show (∫ x, G x ∂μ) = μ.real Kᶜ * 2 by
      unfold G;rw [integral_indicator h.compl,setIntegral_const,smul_eq_mul]] at j
  exact j

theorem weak_moving (q : Tendsto Z atTop (𝓝 η))
    (a : localLimit U F) (h : Continuous F) (m : ∀ n, Measurable (U n))
    (b : ∀ n x, |U n x| ≤ 1) (v : ∀ x, |F x| ≤ 1) :
    Tendsto (fun n => ∫ x, U n x ∂(Z n).toMeasure) atTop (𝓝 (∫ x, F x ∂η.toMeasure)) := by
  have f : Tame F := ⟨h.measurable,1,v⟩
  have l := weak_test q h f
  have c := isTightMeasureSet_of_isCompact_closure q.isCompact_insert_range.closure
  rw [Metric.tendsto_nhds]
  intro ε he
  have r : 0 < ε/5 := by positivity
  obtain ⟨K,hK,e⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp c
    (ENNReal.ofReal (ε/5)) (ENNReal.ofReal_pos.mpr r)
  filter_upwards [local_uniform a h hK r,Metric.tendsto_nhds.mp l _ r] with n u w
  have k := e _ ⟨Z n,Set.mem_insert_of_mem _ (Set.mem_range_self n),rfl⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) r.le] at k
  have g : Tame (U n) := ⟨m n,1,b n⟩
  have z := localized_mean (Z n).toMeasure ((m n).sub h.measurable)
    (fun x => (abs_sub _ _).trans (by linarith [b n x,v x])) hK.measurableSet r u
  simp only [Pi.sub_apply] at z
  rw [integral_sub (tame_int g) (tame_int f)] at z
  apply (dist_triangle _ (∫ x, F x ∂(Z n).toMeasure) _).trans_lt
  rw [Real.dist_eq]
  rw [←measureReal_def] at k
  linarith
-- REPORTS
end SK
end
end
#check SK.local_uniform
#print axioms SK.local_uniform
#check SK.localized_mean
#print axioms SK.localized_mean
#check SK.weak_moving
#print axioms SK.weak_moving
