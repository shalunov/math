module

public import SKR102MixedSlabTraceBound

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal Topology
namespace SK.PhysicalRenewal.Mehl

private theorem r102_two_slab_real_summable {I : Type*} {V : I→ℝ} {M : ℝ}
    (h : (∑' i,ENNReal.ofReal |V i|)≤ENNReal.ofReal M) : Summable V := by
  have hn : (∑' i,ENNReal.ofReal |V i|) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  apply Summable.of_norm
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,Real.norm_eq_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using hs

/-- For a pair of actual ordered simplexes, one finite absolute
occupation estimate also justifies integrating the complete basis
trace term by term. The absolute bound is needed only on positive
gaps, not on the measure-zero faces. -/
theorem r102_two_slab_integral_trace_commute {I : Type*} [Countable I] {t s M : ℝ}
    (ht : 0<t) (hs : 0<s) (hM : 0≤M) (n m : ℕ)
    (F : I→(Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ)
    (hF : ∀i,Continuous (Function.uncurry (F i)))
    (h : ∀d e,(∀i,0<d i)→(∑ i,d i)=t→(∀i,0<e i)→(∑ i,e i)=s→
      (∑' i,ENNReal.ofReal |F i d e|)≤ENNReal.ofReal M) :
    (∑' i,twoSlabCalendarIntegral n m t s (F i)) =
      twoSlabCalendarIntegral n m t s (fun d e=>∑' i,F i d e) := by
  let G (r : Finset I) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ) := ∑ i∈r,F i d e
  have hG (r : Finset I) : Continuous (Function.uncurry (G r)) :=
    continuous_finsetSum _ (fun i _=>hF i)
  have hB (r : Finset I) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ)
      (hd : ∀i,0<d i) (hdt : (∑ i,d i)=t) (he : ∀i,0<e i) (hes : (∑ i,e i)=s) :
      ‖G r d e‖≤M := by
    rw [Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs (fun i=>F i d e) r).trans
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg (F i d e))]
    exact (ENNReal.sum_le_tsum r).trans (h d e hd hdt he hes)
  have hT := twoSlabCalendarIntegral_tendsto n m ht hs hM G
    (fun d e=>∑' i,F i d e) hG hB
    (fun d e hd hdt he hes=>(r102_two_slab_real_summable (h d e hd hdt he hes)).hasSum)
  have hFin (r : Finset I) :
      twoSlabCalendarIntegral n m t s (G r)=∑ i∈r,twoSlabCalendarIntegral n m t s (F i) :=
    twoSlabCalendarIntegral_finset_sum r n m t s F (fun i _=>hF i)
  simp_rw [hFin] at hT
  exact tendsto_nhds_unique
    (r102_two_slab_real_summable (twoSlabCalendarIntegral_absolute_sum n m ht hs hM F hF h)).hasSum hT

/-- Once the actual two-slab matrix coefficients have been formed, the
normalized bath polynomial and the two exact simplex factorials justify
both trace exchanges separately from any equality with an operator
semigroup. The bounded flip rate can include the finite site count. -/
theorem r102_two_slab_factorial_trace_exchange {I : Type*} [Countable I] {t s C κ : ℝ}
    (ht : 0<t) (hs : 0<s) (hC : 0≤C) (hκ : 0≤κ) (dim : ℕ)
    (F : (p : ℕ×ℕ)→I→(Fin (p.1+1)→ℝ)→(Fin (p.2+1)→ℝ)→ℝ)
    (hF : ∀p i,Continuous (Function.uncurry (F p i)))
    (ha : ∀ p d e,(∀i,0<d i)→(∑ i,d i)=t→(∀i,0<e i)→(∑ i,e i)=s→
      (∑' i,ENNReal.ofReal |F p i d e|)≤
        ENNReal.ofReal (C*((p.1:ℝ)+(p.2:ℝ)+2)^dim*κ^(p.1+p.2))) :
    let v := fun p i=>twoSlabCalendarIntegral p.1 p.2 t s (F p i)
    Summable (fun q : (ℕ×ℕ)×I=>|v q.1 q.2|) ∧
    (∀p, (∑' i,v p i)=twoSlabCalendarIntegral p.1 p.2 t s (fun d e=>∑' i,F p i d e)) ∧
    (∑' i,∑' p,v p i) =
      ∑' p,twoSlabCalendarIntegral p.1 p.2 t s (fun d e=>∑' i,F p i d e) := by
  intro v
  have hM (p : ℕ×ℕ) : 0≤C*((p.1:ℝ)+(p.2:ℝ)+2)^dim*κ^(p.1+p.2) := by positivity
  have hV (p : ℕ×ℕ) : (∑' i,ENNReal.ofReal |v p i|)≤
      ENNReal.ofReal (C*((p.1:ℝ)+(p.2:ℝ)+2)^dim*
        (((κ*t)^p.1/(p.1.factorial:ℝ))*((κ*s)^p.2/(p.2.factorial:ℝ)))) := by
    have b := twoSlabCalendarIntegral_absolute_sum p.1 p.2 ht hs (hM p) (F p) (hF p) (ha p)
    change (∑' i,ENNReal.ofReal |v p i|)≤_ at b
    refine b.trans_eq ?_
    rw [orderedVolume_factorial,orderedVolume_factorial,mul_pow,mul_pow,pow_add]
    congr 1
    ring
  obtain ⟨hAbs,hSwap⟩ := marked_trace_exchange v dim hC (mul_nonneg hκ ht.le) (mul_nonneg hκ hs.le) hV
  have hTerm (p : ℕ×ℕ) :
      (∑' i,v p i)=twoSlabCalendarIntegral p.1 p.2 t s (fun d e=>∑' i,F p i d e) :=
    r102_two_slab_integral_trace_commute ht hs (hM p) p.1 p.2 (F p) (hF p) (ha p)
  exact ⟨hAbs,hTerm,hSwap.trans (tsum_congr hTerm)⟩

#print axioms r102_two_slab_integral_trace_commute
#print axioms r102_two_slab_factorial_trace_exchange
end SK.PhysicalRenewal.Mehl
