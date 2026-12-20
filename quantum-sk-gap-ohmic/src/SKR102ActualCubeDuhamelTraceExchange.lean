module

public import SKR102FiniteCubeLabelTraceEnvelope
public import SKR102FixedLabeledOscillatorWord

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped InnerProductSpace ENNReal
namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {J I : Type*} [Fintype J]

/-- The arbitrary extension is never read by a length-k word. Keeping
it positive allows the concrete longest-gap bound to be used literally
on positive simplex cells. -/
def r102TraceClockExtend {k : ℕ} (d : Fin (k+1)→ℝ) (i : ℕ) : ℝ :=
  if hi : i<k+1 then d ⟨i,hi⟩ else 1

theorem r102_trace_clock_extend_positive {k : ℕ} {d : Fin (k+1)→ℝ}
    (hd : ∀i,0<d i) (i : ℕ) : 0<r102TraceClockExtend d i := by
  unfold r102TraceClockExtend
  split
  · apply hd
  · exact zero_lt_one

theorem r102_trace_clock_extend_sum {k : ℕ} (d : Fin (k+1)→ℝ) :
    orderedClockSum (r102TraceClockExtend d) k=∑ i,d i := by
  unfold orderedClockSum
  rw [Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl (fun i hi=>by simp only [r102TraceClockExtend,dif_pos (Finset.mem_range.mp hi)])

def r102TraceLabelInsertions {N k : ℕ} (X : Fin N→E→L[ℝ] E)
    (w : Fin k→Fin N) (i : ℕ) : E→L[ℝ] E :=
  if h : (0 < i ∧ i ≤ k) then X (w ⟨i-1,by omega⟩) else ContinuousLinearMap.id ℝ E

omit [CompleteSpace E] in
theorem r102_trace_label_norm {N k : ℕ} (X : Fin N→E→L[ℝ] E) (hX : ∀i,‖X i‖≤1)
    (w : Fin k→Fin N) (i : ℕ) : ‖r102TraceLabelInsertions X w i‖≤1 := by
  unfold r102TraceLabelInsertions
  split
  · exact hX _
  · exact ContinuousLinearMap.norm_id_le

def r102CubeTraceIntegrand {N : ℕ} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (Γ β : ℝ) (p : ℕ×ℕ) (q : I)
    (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ) : ℝ :=
  Γ^(p.1+p.2) *
    ∑ w : (Fin p.1→Fin N)×(Fin p.2→Fin N),
      ⟪a q,r102IndexedHeatWord
        (fun i=>r102SpinBathSlabHeat hΩ b₁ H₁ (r102TraceClockExtend e i))
        (r102TraceLabelInsertions X w.2) p.2
          (r102IndexedHeatWord
            (fun i=>r102SpinBathSlabHeat hΩ b₀ H₀ (r102TraceClockExtend d i))
            (r102TraceLabelInsertions X w.1) p.1 (a q))⟫_ℝ/r102FreeBathPartition Ω β

/-- The entire labeled oscillator Duhamel integrand is absolutely
summable after both ordered calendars, and both trace exchanges hold.
The assumption is continuity of actual finite word matrix entries;
there is deliberately no assumed original semigroup expansion, cut
bijection for paths, or identification of a selected Gibbs optimizer. -/
theorem r102_cube_two_slab_dyson_trace_exchange [Countable I] {N : ℕ} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (hX : ∀i,‖X i‖≤1) (Γ : ℝ) {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (hcont : ∀p q,Continuous (Function.uncurry
      (r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ (t+s) p q))) :
    let F := r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ (t+s)
    let v := fun p q=>twoSlabCalendarIntegral p.1 p.2 t s (F p q)
    Summable (fun q : (ℕ×ℕ)×I=>|v q.1 q.2|) ∧
    (∀p,(∑' i,v p i)=twoSlabCalendarIntegral p.1 p.2 t s (fun d e=>∑' i,F p i d e)) ∧
    (∑' i,∑' p,v p i)=∑' p,twoSlabCalendarIntegral p.1 p.2 t s (fun d e=>∑' i,F p i d e) := by
  intro F v
  let K := r102ManyBodyTraceConstant (Cube N) (t+s) C
  refine r102_two_slab_factorial_trace_exchange ht hs (r102_many_body_trace_constant_nonneg (Cube N) (t+s) C)
    (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg Γ)) (Fintype.card J) F hcont ?_
  intro p d e hd hdt he hes
  let W := (Fin p.1→Fin N)×(Fin p.2→Fin N)
  let V (w : W) (q : I) :=
      ⟪a q,r102IndexedHeatWord
        (fun i=>r102SpinBathSlabHeat hΩ b₁ H₁ (r102TraceClockExtend e i))
        (r102TraceLabelInsertions X w.2) p.2
          (r102IndexedHeatWord
            (fun i=>r102SpinBathSlabHeat hΩ b₀ H₀ (r102TraceClockExtend d i))
            (r102TraceLabelInsertions X w.1) p.1 (a q))⟫_ℝ/r102FreeBathPartition Ω (t+s)
  have hV (w : W) : (∑' q,ENNReal.ofReal |V w q|)≤
      ENNReal.ofReal (K*((p.1:ℝ)+(p.2:ℝ)+2)^Fintype.card J) := by
    simpa only [V,K,r102_trace_clock_extend_sum,hdt,hes] using
      r102_two_slab_many_body_normalized_abs hΩ a b₀ b₁ hC H₀ H₁
        (r102TraceLabelInsertions X w.1) (r102TraceLabelInsertions X w.2)
        (r102_trace_label_norm X hX w.1) (r102_trace_label_norm X hX w.2)
        (r102TraceClockExtend d) (r102TraceClockExtend e)
        (r102_trace_clock_extend_positive hd) (r102_trace_clock_extend_positive he) p.1 p.2
  exact r102_finite_cube_trace_label_envelope N p.1 p.2 Γ V
    (mul_nonneg (r102_many_body_trace_constant_nonneg (Cube N) (t+s) C) (by positivity)) hV

#print axioms r102_cube_two_slab_dyson_trace_exchange
end SK.PhysicalRenewal.Mehl
