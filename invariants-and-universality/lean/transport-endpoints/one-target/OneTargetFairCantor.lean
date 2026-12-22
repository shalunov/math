
module
public import OneTargetCompletion
public import JPCube

public section
open scoped Classical ENNReal Topology MeasureTheory
open MeasureTheory Set Filter Function Topology
open InvariantsUniversality.JPCube
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.OneTarget

/-- The book's fair tape, using the existing normalized XOR Haar law. -/
noncomputable def fairTape : ProbabilityMeasure Cantor := ⟨fairHaar,inferInstance⟩

private theorem fairSingleton_eq (x y : Cantor) :
    fairHaar {x} = fairHaar {y} := by
  let a (n : ℕ) := decide (x n ≠ y n)
  let flip (z : Cantor) (n : ℕ) := if a n then !z n else z n
  have hf : Continuous flip := by
    apply continuous_pi
    intro i
    by_cases h : a i
    · change Continuous (fun z : Cantor => if a i then !z i else z i)
      simp only [h,ite_true]
      exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
    · change Continuous (fun z : Cantor => if a i then !z i else z i)
      simpa [h] using (continuous_apply i : Continuous (fun z : Cantor => z i))
  have hx : flip x = y := by
    funext n
    change (if decide (x n ≠ y n) then !(x n) else x n) = y n
    cases x n <;> cases y n <;> decide
  have hinj : Injective flip := by
    intro p q hp
    funext n
    have hh := congrFun hp n
    change (if a n then !p n else p n) = (if a n then !q n else q n) at hh
    by_cases h : a n <;> simpa [h] using hh
  have ht := fairHaar_translate a
  change fairHaar.map flip = fairHaar at ht
  have pre : flip ⁻¹' {y} = {x} := by
    rw [← hx]
    ext z
    exact ⟨fun hz => hinj hz,fun hz => congrArg flip hz⟩
  have ht' := congrArg (fun v : Measure Cantor => v {y}) ht
  rwa [Measure.map_apply hf.measurable (measurableSet_singleton y),pre] at ht'

instance fairTape_nullSingleton : NullSingletonClass (fairTape : Measure Cantor) := by
  constructor
  intro x
  change fairHaar {x} = 0
  by_contra hn
  let f (i : ℕ) : Cantor := fun j => decide (i=j)
  have hf : Injective f := by
    intro i j hij
    have hh := congrFun hij i
    simpa [f,eq_comm] using hh.symm
  have hi : (range f).Infinite := infinite_range_of_injective hf
  have htop : fairHaar (range f) = ∞ :=
    hi.meas_eq_top ⟨_, hn, fun y _ => (fairSingleton_eq x y).le⟩
  exact (measure_ne_top _ _) htop



/-- Every prescribed n-bit word has exactly mass 2⁻ⁿ; this identifies the
normalized XOR Haar tape with the literal iid fair tape in the chapter. -/
theorem fairTape_prefix (n : ℕ) (w : Fin n → Bool) :
    (fairTape : Measure Cantor) {x | ∀ i : Fin n, x i = w i} = ((2 : ℝ≥0∞)^n)⁻¹ := by
  let E (w : Fin n → Bool) : Set Cantor := {x | ∀ i : Fin n, x i = w i}
  have hm (w : Fin n → Bool) : MeasurableSet (E w) := by
    have heq : E w = ⋂ i : Fin n, (fun x : Cantor => x i) ⁻¹' {w i} := by ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin n => (continuous_apply (i : ℕ)).measurable (measurableSet_singleton (w i))
  have htrans (v : Fin n → Bool) : fairHaar (E v) = fairHaar (E w) := by
    let a (i : ℕ) : Bool := if h : i < n then decide (v ⟨i,h⟩ ≠ w ⟨i,h⟩) else false
    let T (x : Cantor) (i : ℕ) : Bool := if a i then !x i else x i
    have hT : Continuous T := by
      apply continuous_pi
      intro i
      change Continuous (fun z : Cantor => if a i then !z i else z i)
      by_cases h : a i
      · simp only [h,ite_true]
        exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
      · simpa [h] using (continuous_apply i : Continuous (fun z : Cantor => z i))
    have ht := fairHaar_translate a
    change fairHaar.map T = fairHaar at ht
    have pre : T ⁻¹' E w = E v := by
      ext x
      change (∀ i : Fin n, T x i = w i) ↔ (∀ i : Fin n, x i = v i)
      have he (i : Fin n) : T x i = w i ↔ x i = v i := by
        dsimp [T,a]
        simp only [dite_eq_left i.isLt]
        cases x i <;> cases v i <;> cases w i <;> decide
      exact forall_congr' he
    have ht' := congrArg (fun p : Measure Cantor => p (E w)) ht
    rwa [Measure.map_apply hT.measurable (hm w),pre] at ht'
  have hunion : (⋃ v, E v) = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨fun i => x i,fun _ => rfl⟩⟩
  have hd : Pairwise (Disjoint on E) := by
    intro v v' hn
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hn (funext fun i => (hx i).symm.trans (hx' i))
  have htot : 1 = (2 : ℝ≥0∞)^n * fairHaar (E w) := by
    have h := measure_iUnion (μ := fairHaar) hd hm
    rw [hunion,measure_univ,tsum_fintype] at h
    simp_rw [htrans] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,Fintype.card_fin] at h
    simpa [Nat.cast_pow] using h
  have hpow : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hpfin : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  change fairHaar (E w) = _
  calc
    _ = ((2 : ℝ≥0∞)^n * fairHaar (E w)) * ((2 : ℝ≥0∞)^n)⁻¹ := by
      rw [mul_comm ((2 : ℝ≥0∞)^n), ENNReal.mul_inv_cancel_right hpow hpfin]
    _ = _ := by rw [← htot,one_mul]

/-- The statement for the literal fair Cantor tape, with precisely the book's
measurable protection map and no closedness assumption on the analytic order. -/
theorem one_target_fairCantor {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) [NullSingletonClass (μ : Measure X)]
    {i : X × Cantor → X} (hi : Measurable i) (hinj : Injective i)
    {R : Set (X × X)} (hR : AnalyticSet R)
    (htrans : ∀ x y z : X, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R)
    (hprot : ∀ z : X × Cantor, (i z,z.1) ∈ R ∧ (z.1,i z) ∈ R) :
    (sSup (range (fun ν : ProbabilityMeasure X =>
      sSup (coupledScores μ ν R) - sSup (mapScores μ ν R))) =
      1-sSup (mapScores μ (protectedTarget μ fairTape i) R) ∧
      1-sSup (mapScores μ (protectedTarget μ fairTape i) R) =
      sInf (range (fun P : ReplayPair μ fairTape =>
        (μ : Measure X).real {x | (x,(P.read x).1) ∉ R}))) ∧
    (((∀ (ν : ProbabilityMeasure X) (q : CompactQuotaLaw μ ν),
      IsGreatest (coupledScores μ ν R) (q.measure.real R) →
      q.measure.real R ∈ mapScores μ ν R) ↔
    1 ∈ mapScores μ (protectedTarget μ fairTape i) R) ∧
    (1 ∈ mapScores μ (protectedTarget μ fairTape i) R ↔ HasDiffuseForward μ R)) :=
  ⟨one_target_exact_worst_gap μ fairTape hi hinj hR htrans hprot,
    one_target_all_three μ fairTape hi hinj hR htrans hprot⟩

end InvariantsUniversality.Transport.OneTarget
