module
public import SKTestedDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def offIntegral (β : ℝ) (j : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ)
    (μ : Measure (History n)) :=
  ∫ x, T x * ((∑ i ∈ Finset.univ.erase e, staticCoord β (x e,x i)^j) -
    m * ∫ y, staticCoord β (x e,y)^j ∂μ) ∂iidPaths μ m

theorem erased_integral {P : Type} [MeasurableSpace P] {ν : Measure P} [IsProbabilityMeasure ν]
    (e : Fin m) {U A : P → ℝ} {V : Fin m → P → ℝ}
    (w : Tame U) (l : ∀ i, Tame (V i)) (b : Tame A) :
    (∫ x, U x * ((∑ i ∈ Finset.univ.erase e, V i x) - A x) ∂ν) =
    (∫ x, U x * ((∑ i, V i x) - A x) ∂ν) - ∫ x, U x * V e x ∂ν := by
  rw [← integral_sub (tame_int (tame_mul w (tame_sub (tame_sum l) b))) (tame_int (tame_mul w (l e)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun i => V i x) (Finset.mem_univ e)]
  ring

theorem erase_self {μ : Measure (History n)} [IsProbabilityMeasure μ]
    (β : ℝ) (j : ℕ) (e : Fin m) (w : Tame T) :
    offIntegral β j e T μ = cavityPairing β j e T μ - ∫ x, diagTest β j e T x ∂iidPaths μ m := by
  let V := fun (i : Fin m) (x : Fin m → History n) => staticCoord β (x e,x i)^j
  have t := static_pow_tame β n j
  have l (i : Fin m) : Tame (V i) := by
    have u : Measurable (fun x : Fin m → History n => (x e,x i)) := by fun_prop
    exact pair_tame (r:=fun x : Fin m → History n => (x e,x i)) t u
  have b := tame_mul (tame_const (m:ℝ))
    (pair_tame (r:=fun x : Fin m → History n => x e) (tame_avg t μ) (measurable_pi_apply e))
  exact erased_integral (ν:=iidPaths μ m) e w l b

def offAvg (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ)
    (j : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ) :=
  ∫ J, ∫ z, offIntegral β j e T (commonBath Γ β γ X a J z) ∂powerLaw n ∂disorder n

theorem off_avg (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (k : ℕ) (e : Fin m) (w : Tame T) :
    offAvg Γ β γ X a (k+1) e T =
    annealedPairing Γ β γ X a (k+1) e T - testAvg Γ β γ X a (diagTest β (k+1) e T) := by
  have i := (sample_parts hg hb hn ha γ X k e w).2.1
  have l := sample_test_int hg hb hn ha γ X (diag_test_tame β (k+1) e w)
  unfold combinedLaw at l
  rw [testAvg,combinedLaw,integral_prod _ l,annealedPairing,← integral_sub i l.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [l.prod_right_ae] with J q
  have := cavity_prob hg hb X J
  refine Eq.trans ?_ (integral_sub (cavity_pair_int (μ:=cavityBath Γ β X J) hn β γ ha (k+1) e w) q)
  apply integral_congr_ae
  filter_upwards [(common_average hn).1] with z b
  have : IsProbabilityMeasure (commonBath Γ β γ X a J z) :=
    reweight_prob _ ⟨common_meas β γ a z,_,fun p => (common_price hn a ha z b β γ p).2⟩
  exact erase_self (μ:=commonBath Γ β γ X a J z) β _ e w

-- REPORTS
end SK
end
end
#check SK.erased_integral
#print axioms SK.erased_integral
#check SK.erase_self
#print axioms SK.erase_self
#check SK.off_avg
#print axioms SK.off_avg
