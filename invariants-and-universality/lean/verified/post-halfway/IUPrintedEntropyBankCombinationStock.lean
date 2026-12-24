module
public import IUPrintedEntropyMixedCostsStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section
variable {X : Type*} [MeasurableSpace X] {I : Set (EntropyAllowed X)}

theorem CountableEntropyBank.combine (A B : CountableEntropyBank I) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤1) :
    ∃ D : CountableEntropyBank I, D.cover=entropyMix t A.cover B.cover := by
  let p (n : ℕ) := if n=0 then ENNReal.ofReal (1-t) else if n=1 then ENNReal.ofReal t else 0
  have hS (g : ℕ→ℝ≥0∞) :
      ∑' n,p n*g n=ENNReal.ofReal (1-t)*g 0+ENNReal.ofReal t*g 1 := by
    rw [tsum_eq_sum (s:=({0,1}:Finset ℕ))]
    · simp [p]
    · intro i hi
      have h0 : i≠0 := fun e=>hi (by simp [e])
      have h1 : i≠1 := fun e=>hi (by simp [e])
      simp [p,h0,h1]
  have hp : ∑' n,p n=1 := by
    have H := hS (fun _=>1)
    simp only [mul_one] at H
    rw [H,←ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht,sub_add_cancel,ENNReal.ofReal_one]
  let C n := if n=0 then A else B
  obtain ⟨D,hD⟩ := fromMixture C p hp
  refine ⟨D,funext fun x=>?_⟩
  have hterm (a : ℝ) (h : 0≤a) (U : CountableEntropyBank I) :
      (ENNReal.ofReal a*U.coverENN x).toReal=a*U.cover x := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h]
    rfl
  have fin (a : ℝ) (U : CountableEntropyBank I) : ENNReal.ofReal a*U.coverENN x≠∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((U.coverENN_le x).trans_lt ENNReal.one_lt_top).ne
  unfold cover
  rw [hD,hS]
  simp only [C,ite_eq_left rfl,one_ne_zero,ite_false]
  rw [ENNReal.toReal_add (fin _ _) (fin _ _),hterm _ (sub_nonneg.mpr ht1),hterm _ ht]
  rfl

variable (π : Measure X) [IsProbabilityMeasure π]

theorem FiniteEntropyBank.combine (A B : FiniteEntropyBank I) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤1) :
    ∃ D : FiniteEntropyBank I, D.cover=ᵐ[π] entropyMix t A.cover B.cover := by
  let c := (1-t) • A.value π+t • B.value π
  have h : c∈entropyFiniteHull π I :=
    (convex_convexHull ℝ _) (A.value_mem π) (B.value_mem π) (sub_nonneg.mpr ht1) ht (sub_add_cancel _ _)
  obtain ⟨D,hD⟩ := (FiniteEntropyBank.value_range_iff π c).mp h
  refine ⟨D,?_⟩
  have hE := D.value_read π
  rw [hD] at hE
  filter_upwards [hE,A.value_read π,B.value_read π,
    Lp.coeFn_add ((1-t) • A.value π) (t • B.value π),
    Lp.coeFn_smul (1-t) (A.value π),Lp.coeFn_smul t (B.value π)] with x hD' hA hB hc ha hb
  rw [←hD']
  dsimp only [c]
  rw [hc,Pi.add_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,hA,hB]
  rfl

theorem finite_cover_cost_buffer {n : ℕ} (J : Fin n→EntropyAllowed X) (hJ : ∀ i,J i∈I)
    (hc : ∀ᵐ x ∂π, ∃ i,x∈(J i).val) :
    ∃ B : FiniteEntropyBank I, functionEntropy π B.cover≠∞ := by
  have hN : n≠0 := by
    intro e
    subst n
    obtain ⟨x,i,_⟩ := hc.exists
    exact Fin.elim0 i
  have hNp : (0:ℝ)<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let w : ℝ := (n:ℝ)⁻¹
  have hw : 0<w := inv_pos.mpr hNp
  let B : FiniteEntropyBank I :=
    ⟨n,J,hJ,fun _=>w,fun _=>hw.le,by simp [w,hNp.ne']⟩
  have hp : ∀ᵐ x ∂π, w≤B.cover x := by
    filter_upwards [hc] with x hx
    obtain ⟨i,hi⟩ := hx
    have h := Finset.single_le_sum (f:=fun j : Fin n=>(J j).val.indicator (fun _=>w) x)
      (fun j _=>by by_cases hj : x∈(J j).val <;> simp [hj,hw.le]) (Finset.mem_univ i)
    simpa only [FiniteEntropyBank.cover,B,indicator_of_mem hi] using h
  have hΦ : functionEntropy π B.cover≤ENNReal.ofReal (-Real.log w) := by
    unfold functionEntropy
    have hcst : (∫⁻ _ : X, ENNReal.ofReal (-Real.log w) ∂π)=ENNReal.ofReal (-Real.log w) := by simp
    rw [←hcst]
    apply lintegral_mono_ae
    filter_upwards [hp] with x hx
    simp only [extendedLogLoss,ite_eq_left (hw.trans_le hx)]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hw hx))
  exact ⟨B,(hΦ.trans_lt ENNReal.ofReal_lt_top).ne⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.CountableEntropyBank.combine
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.finite_cover_cost_buffer
