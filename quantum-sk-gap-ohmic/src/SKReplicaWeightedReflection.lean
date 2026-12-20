module
public import SKReplicaReflection
public import SKClockSquare

@[expose] public section
noncomputable section
open MeasureTheory Set Finset BigOperators Micro
open scoped Classical
namespace SK

variable {n : ℕ} {R I : Type*} [Fintype R] [Fintype I]

theorem replicaReflect_int (d : Cube n→ℝ) {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (S : Finset ℝ) (F : (R→HalfPins S n)→ℝ) :
    Integrable (replicaReflect S β F) (Measure.pi (fun _ : R=>gibbsLoops d Γ β)) := by
  have hprob := gibbs_probability d hg hb.le
  let μ : R→Measure (History n) := fun _=>gibbsLoops d Γ β
  let _ (a : R) : IsProbabilityMeasure (μ a) := hprob
  let _ (a : R) : IsFiniteMeasure (μ a) := by infer_instance
  let _ (a : R) : SigmaFinite (μ a) := by infer_instance
  have hip (g h : R→HalfPins S n) :
      Integrable (fun p : R→History n=> (F g : ℂ)*(F h : ℂ)*
        ∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) (Measure.pi μ) :=
    (Integrable.fintype_prod (μ:=μ) (fun a=>obs_int _ (μ a))).const_mul _
  have h : Integrable (fun p=>(replicaReflect S β F p:ℂ)) (Measure.pi μ) := by
    simp_rw [replica_reflect_expansion]
    exact integrable_finsetSum _ (fun g _=>integrable_finsetSum _ (fun h _=>hip g h))
  exact h.re

def actualReplicaPairAt (p : R→History n) (a b : R) (u v : ℝ) : ℝ :=
  overlap (spinPath (p a) u) (spinPath (p b) v)

def reflectedReplicaQuadratic (β : ℝ) (t : I→ℝ) (r : I→R) (b : I→ℝ)
    (p : R→History n) : ℝ :=
  ∑ j,∑ k,b j*b k*actualReplicaPairAt p (r j) (r k) (t j) (β-t k)

def weightedReplicaLinear (S : Finset ℝ) (t : I→↥S) (r : I→R) (b : I→ℝ)
    (P : (R→HalfPins S n)→ℝ) (i : Fin n) (p : R→HalfPins S n) : ℝ :=
  P p * ∑ j,b j*SK.s (p (r j) (t j)) i

set_option linter.unusedSectionVars false in
theorem weightedReplica_sum_identity (S : Finset ℝ) (β : ℝ) (t : I→↥S) (r : I→R) (b : I→ℝ)
    (P : (R→HalfPins S n)→ℝ) (p : R→History n) :
    P (fun a=>forwardRead S (p a))*P (fun a=>reflectRead S β (p a))*
        reflectedReplicaQuadratic β (fun j=>(t j).1) r b p =
      (∑ i : Fin n, replicaReflect S β (weightedReplicaLinear S t r b P i) p)/(n:ℝ) := by
  let A (i : Fin n) (j : I) := SK.s (spinPath (p (r j)) (t j).1) i
  let B (i : Fin n) (j : I) := SK.s (spinPath (p (r j)) (β-(t j).1)) i
  let W₀ := P (fun a=>forwardRead S (p a))
  let W₁ := P (fun a=>reflectRead S β (p a))
  change W₀*W₁*(∑ j,∑ k,b j*b k*((∑ i : Fin n,A i j*B i k)/(n:ℝ))) =
    (∑ i : Fin n,(W₀*∑ j,b j*A i j)*(W₁*∑ k,b k*B i k))/(n:ℝ)
  have hdiv :
      (∑ j,∑ k,b j*b k*((∑ i : Fin n,A i j*B i k)/(n:ℝ))) =
        (∑ j,∑ k,b j*b k*(∑ i : Fin n,A i j*B i k))/(n:ℝ) := by
    simp only [Finset.sum_div,mul_div_assoc]
  rw [hdiv,← mul_div_assoc]
  congr 1
  have h (j k : I) :
      b j*b k*(∑ i : Fin n,A i j*B i k)=∑ i : Fin n,(b j*A i j)*(b k*B i k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [h]
  rw [show (∑ j,∑ k,∑ i : Fin n,(b j*A i j)*(b k*B i k)) =
      ∑ i : Fin n,∑ j,∑ k,(b j*A i j)*(b k*B i k) from by
    calc
      _ = ∑ j,∑ i : Fin n,∑ k,(b j*A i j)*(b k*B i k) := by
        apply sum_congr rfl
        intro j _
        exact sum_comm
      _ = _ := sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  ring

/-- Exact finite independent physical replicas, averaged over their
    common spatial sites. The left and reflected copies of P see the
    whole first-half marked observation jointly. -/
theorem actual_weighted_replica_reflection (d : Cube n→ℝ) {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2))
    (t : I→↥S) (r : I→R) (b : I→ℝ) (P : (R→HalfPins S n)→ℝ) :
    0 ≤ ∫ p : R→History n,
      P (fun a=>forwardRead S (p a))*P (fun a=>reflectRead S β (p a))*
        reflectedReplicaQuadratic β (fun j=>(t j).1) r b p
      ∂Measure.pi (fun _ : R=>gibbsLoops d Γ β) := by
  simp_rw [weightedReplica_sum_identity]
  rw [integral_div,integral_finsetSum _ (fun i _=>replicaReflect_int d hg hb _ _)]
  exact div_nonneg (sum_nonneg (fun i _=>actual_replicated_reflection d hg hb hs _))
    (Nat.cast_nonneg _)

end SK
end
end
#print axioms SK.replicaReflect_int
#print axioms SK.actual_weighted_replica_reflection
