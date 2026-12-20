module
public import SKReplicaTensorGram
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open MeasureTheory Matrix Finset Set Micro WardSpectral
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {R : Type*} [Fintype R]

abbrev HalfPins (S : Finset ℝ) (n : ℕ) := ↥S→Cube n

def reflectRead (S : Finset ℝ) (β : ℝ) (p : History n) : HalfPins S n :=
  fun t=>spinPath p (β-t.1)

def forwardRead (S : Finset ℝ) (p : History n) : HalfPins S n :=
  fun t=>spinPath p t.1

def reflectPinPlan (S : Finset ℝ) (g : HalfPins S n) : Plan n :=
  testPlan S (fun _=>1) g

theorem exact_reflectPin_read (S : Finset ℝ) (g : HalfPins S n) (f : ℝ→Cube n) :
    observe f (reflectPinPlan S g) = if (fun t : ↥S=>f t.1)=g then 1 else 0 := by
  simp only [reflectPinPlan,testPlan,observe,Complex.ofReal_one,one_mul,select_eval,
    Finset.mem_sort]
  have h : (∀ t ∈ S,f t=fillTimes S g t) ↔ (fun t : ↥S=>f t.1)=g := by
    constructor
    · intro hh
      funext t
      simpa only [fillTimes,dif_pos t.2] using hh t.1 t.2
    · intro hh t ht
      simpa only [fillTimes,dif_pos ht] using congrFun hh ⟨t,ht⟩
  simp only [h]

def replicaReflect (S : Finset ℝ) (β : ℝ) (F : (R→HalfPins S n)→ℝ)
    (p : R→History n) : ℝ :=
  F (fun a=>forwardRead S (p a)) * F (fun a=>reflectRead S β (p a))

def replicaReflectedPlan (S : Finset ℝ) (β : ℝ) (g h : HalfPins S n) : Plan n :=
  reflectPinPlan S g ++ mirror β (reflectPinPlan S h)

theorem replica_plan_panel_product (S : Finset ℝ) (β : ℝ) (g h : R→HalfPins S n)
    (p : R→History n) :
    (∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) =
      if (fun a=>forwardRead S (p a))=g ∧ (fun a=>reflectRead S β (p a))=h then 1 else 0 := by
  simp only [replicaReflectedPlan,observe_append,observe_mirror,exact_reflectPin_read]
  have e (u v : HalfPins S n) : star (if u=v then (1:ℂ) else 0) = if u=v then 1 else 0 := by
    split <;> simp
  simp_rw [e]
  have e2 (U V : Prop) [Decidable U] [Decidable V] :
      ((if U then (1:ℂ) else 0)*(if V then 1 else 0)) = if U∧V then 1 else 0 := by
    by_cases hu : U <;> by_cases hv : V <;> simp [hu,hv]
  simp_rw [e2,Finset.prod_ite_zero]
  simp only [prod_const_one]
  congr 1
  apply propext
  constructor
  · intro hh
    exact ⟨funext fun i=>(hh i (Finset.mem_univ i)).1,funext fun i=>(hh i (Finset.mem_univ i)).2⟩
  · rintro ⟨hg,hh⟩ i _
    exact ⟨congrFun hg i,congrFun hh i⟩

theorem replica_reflect_expansion (S : Finset ℝ) (β : ℝ) (F : (R→HalfPins S n)→ℝ)
    (p : R→History n) :
    (replicaReflect S β F p : ℂ) =
      ∑ g : R→HalfPins S n,∑ h : R→HalfPins S n,(F g : ℂ)*(F h : ℂ)*
        (∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) := by
  rw [replicaReflect,Complex.ofReal_mul]
  simp_rw [replica_plan_panel_product]
  let a : R→HalfPins S n := fun b=>forwardRead S (p b)
  let b : R→HalfPins S n := fun c=>reflectRead S β (p c)
  change (F a : ℂ)*(F b : ℂ) =
    ∑ g : R→HalfPins S n,∑ h : R→HalfPins S n,(F g : ℂ)*(F h : ℂ)*
      (if a=g ∧ b=h then 1 else 0)
  simp_rw [mul_ite,mul_one,mul_zero]
  have hh (g : R→HalfPins S n) :
      (∑ h : R→HalfPins S n,if a=g ∧ b=h then (F g : ℂ)*(F h : ℂ) else 0) =
        if a=g then (F g : ℂ)*(F b : ℂ) else 0 := by
    by_cases e : a=g <;> simp [e]
  simp_rw [hh]
  simp

theorem mixed_trace_entry (A B : Mat (Cube n)) :
    trace (A * star B) = ∑ q : Cube n × Cube n,A q.1 q.2 * star (B q.1 q.2) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]

def replicaHalfEvol (S : Finset ℝ) (d : Cube n→ℝ) (Γ β : ℝ)
    (g : HalfPins S n) (q : Cube n × Cube n) : ℂ :=
  markedM d Γ (β/2) 0 (reflectPinPlan S g) q.1 q.2

/-- Actual simultaneous all-replica reflection. The coefficient is an
    arbitrary real function of all first-half snapshots, not assumed
    to factor by copies or by sites. -/
theorem actual_replicated_reflection_sq (d : Cube n→ℝ) {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) (F : (R→HalfPins S n)→ℝ) :
    (∫ p, replicaReflect S β F p ∂Measure.pi (fun _ : R=>gibbsLoops d Γ β)) =
      (∑ j : R→(Cube n × Cube n),
        ‖∑ g : R→HalfPins S n,(F g : ℂ)*replicaTensor (fun _ : R=>replicaHalfEvol S d Γ β) g j‖^2) /
          (partition (basis d Γ) β)^Fintype.card R := by
  have hprob := gibbs_probability d hg hb.le
  let μ : R→Measure (History n) := fun _=>gibbsLoops d Γ β
  let _ (a : R) : IsProbabilityMeasure (μ a) := hprob
  have hprod (g h : R→HalfPins S n) :
      Integrable (fun p : R→History n=>
        ∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) (Measure.pi μ) :=
    Integrable.fintype_prod (fun a=>obs_int _ _)
  have hint (g h : R→HalfPins S n) :
      Integrable (fun p : R→History n=>(F g : ℂ)*(F h : ℂ)*
        ∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) (Measure.pi μ) :=
    (hprod g h).const_mul _
  have hp (g h : R→HalfPins S n) :
      (∫ p : R→History n,∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))
        ∂Measure.pi μ) =
      ∏ a,∫ p,observe (spinPath p) (replicaReflectedPlan S β (g a) (h a)) ∂μ a :=
    integral_fintype_prod_eq_prod (ι:=R) (𝕜:=ℂ) (μ:=μ)
      (fun a p=>observe (spinPath p) (replicaReflectedPlan S β (g a) (h a)))
  change (∫ p, replicaReflect S β F p ∂Measure.pi μ) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_div,Complex.ofReal_pow]
  simp_rw [replica_reflect_expansion]
  rw [integral_finsetSum _ (fun g _=>integrable_finsetSum _ (fun h _=>hint g h))]
  simp_rw [integral_finsetSum _ (fun h _=>hint _ h),integral_const_mul,hp]
  have hh (g h : HalfPins S n) : (∫ p,observe (spinPath p) (replicaReflectedPlan S β g h)
        ∂gibbsLoops d Γ β) =
      (∑ q : Cube n × Cube n,replicaHalfEvol S d Γ β g q * star (replicaHalfEvol S d Γ β h q)) /
        partition (basis d Γ) β := by
    unfold replicaReflectedPlan replicaHalfEvol reflectPinPlan
    rw [mirror_trace d hg hb (test_order hb hs _ _) (test_order hb hs _ _),mixed_trace_entry]
  dsimp only [μ]
  simp_rw [hh,prod_div_distrib,prod_const,← mul_div_assoc,← sum_div]
  rw [replica_sum_gram,card_univ]

theorem actual_replicated_reflection (d : Cube n→ℝ) {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) (F : (R→HalfPins S n)→ℝ) :
    0 ≤ ∫ p, replicaReflect S β F p ∂Measure.pi (fun _ : R=>gibbsLoops d Γ β) := by
  rw [actual_replicated_reflection_sq d hg hb hs F]
  exact div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (pow_nonneg (partition_pos ..).le _)

end SK
end
end
#print axioms SK.actual_replicated_reflection_sq
#print axioms SK.actual_replicated_reflection
