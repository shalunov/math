module
public import SKBathScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {T : (Fin m → History n) → ℝ}

def cavityPairFn (μ : Measure (History n)) (β γ : ℝ) (a : ℕ → ℝ)
    (k : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ) (z : PowerDraw n) (x : Fin m → History n) :=
  T x * ((∑ j, staticCoord β (x e,x j)^k) -
    m * expoE μ (commonTilt β γ a z) (fun y => staticCoord β (x e,y)^k))

theorem cavity_pair_meas (β γ : ℝ) (a : ℕ → ℝ) (k : ℕ) (e : Fin m) (w : Tame T) :
    Measurable (Function.uncurry (cavityPairFn μ β γ a k e T)) := by
  let A := PowerDraw n × (Fin m → History n)
  let U := fun y : A => commonTilt β γ a y.1
  let V := fun (y : A) (p : History n) => staticCoord β (y.2 e,p)^k
  have u : Measurable (Function.uncurry U) :=
    (power_joint_score n β γ a).comp (f:=fun z : A × History n => (z.1.1,z.2))
      (by unfold A;fun_prop)
  have v : Measurable (Function.uncurry V) :=
    (static_pow_tame β n k).1.comp (f:=fun z : A × History n => (z.1.2 e,z.2))
      (by unfold A;fun_prop)
  refine (w.1.comp measurable_snd).mul (Measurable.sub ?_
    (measurable_const.mul (expo_observable μ u v)))
  refine Finset.measurable_fun_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  exact (static_pow_tame β n k).1.comp (f:=fun z : A => (z.2 e,z.2 j)) (by unfold A;fun_prop)

theorem cavity_pair_int (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    (k : ℕ) (e : Fin m) (w : Tame T) :
    Integrable (fun z => cavityPairing β k e T (reweight μ (commonTilt β γ a z))) (powerLaw n) := by
  have h := cavity_pair_meas (μ:=μ) β γ a k e w
  obtain ⟨C,c⟩ := w.2
  have r : ∀ᵐ z ∂powerLaw n, Tame (commonTilt β γ a z) :=
    (common_average hn).1.mono fun z t => ⟨common_meas β γ a z,_,fun p => (common_price hn a ha z t β γ p).2⟩
  apply Integrable.congr (power_observable (μ:=μ) hn β γ ha h
    (integrable_const (C * ((m:ℝ)+m))) ?_)
  · filter_upwards [r] with z v
    simp only [cavityPairing,cavityPairFn,reweight_int v,expoE]
  filter_upwards [r] with z v
  have cap (x : Fin m → History n) : |cavityPairFn μ β γ a k e T z x| ≤ C*((m:ℝ)+m) := by
    have b (p q : History n) : |staticCoord β (p,q)^k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (static_abs ..)
    rw [cavityPairFn,abs_mul]
    apply mul_le_mul (c x) _ (abs_nonneg _) ((abs_nonneg _).trans (c x))
    apply (abs_sub ..).trans
    apply add_le_add
    · exact (Finset.abs_sum_le_sum_abs ..).trans
        ((sum_le_sum (fun i _ => b (x e) (x i))).trans_eq (by simp))
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (expo_bound v
      (pair_tame (static_pow_tame β n k) (measurable_const.prodMk measurable_id)) (b (x e)))
  exact ⟨⟨h.comp (f:=fun x => (z,x)) (measurable_const.prodMk measurable_id),_,cap⟩,cap⟩

-- REPORTS
end SK
end
end
#check SK.cavity_pair_meas
#print axioms SK.cavity_pair_meas
#check SK.cavity_pair_int
#print axioms SK.cavity_pair_int
