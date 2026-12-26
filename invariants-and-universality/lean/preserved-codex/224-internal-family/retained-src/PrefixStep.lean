import PrefixCore

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
namespace InvariantsUniversality.LeastSupports.GoodPrefix
noncomputable section

def cons (z : Tape × Rows) : Rows := fun i => Nat.casesOn i z.1 z.2

theorem cons_measurable : Measurable cons := by
  apply measurable_pi_iff.mpr
  rintro (_ | i)
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem split (ν : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (ν i)] :
    ((ν 0).prod (infinitePi fun i => ν (Nat.succ i))).map cons = infinitePi ν := by
  have hi : iIndepFun (fun i (w : Rows) => w i) (infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ x => x) (by fun_prop)
  have h := hi.indepFun_set {0} (Ioi 0) (by simp) (by fun_prop)
  have ind : IndepFun (fun w : Rows => w 0) (fun w i => w (Nat.succ i)) (infinitePi ν) :=
    h.comp (φ := fun z : ↥({0} : Set ℕ) → Tape => z ⟨0, rfl⟩)
      (ψ := fun (z : ↥(Ioi 0 : Set ℕ) → Tape) (i : ℕ) => z ⟨i.succ, Nat.succ_pos _⟩)
      (measurable_pi_apply _) (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have mh : Measurable (fun w : Rows => w 0) := measurable_pi_apply _
  have mt : Measurable (fun (w : Rows) i => w (Nat.succ i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have e := ind.map_prod_eq_prod_map_map mh.aemeasurable mt.aemeasurable
  rw [infinitePi_map_eval, map_infinitePi_infinitePi_of_inj (f := Nat.succ)
    Nat.succ_injective] at e
  rw [← e, Measure.map_map cons_measurable (mh.prodMk mt)]
  have inv : cons ∘ (fun w : Rows => (w 0, fun i => w (Nat.succ i))) = id := by
    funext w i
    cases i <;> rfl
  rw [inv, Measure.map_id]

variable {n : ℕ} {K : Set Rows}

theorem splice_cons (p : Fin n → Tape) (x : Tape) (t : Rows) :
    splice p (cons (x, t)) = splice (Fin.snoc p x) t := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumNatEquiv (n+1)).surjective i
  cases j with
  | inl j =>
    rw [finSumNatEquiv_apply_left, front]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last]
      exact back p (cons (x, t)) 0
    · rw [Fin.snoc_castSucc]
      exact front p _ k
  | inr j =>
    rw [finSumNatEquiv_apply_right, back, show n+1+j = n+j.succ by omega, back]
    rfl

variable (μ : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (μ i)]

theorem split_tail (n : ℕ) :
    ((μ n).prod (tail μ (n+1))).map cons = tail μ n := by
  simpa only [tail, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one]
    using split (fun i => μ (n+i))

theorem next_mass (p : Fin n → Tape) (x : Tape) :
    tail μ (n+1) (Prod.mk x ⁻¹' (cons ⁻¹' fiber K p)) = mass μ K (Fin.snoc p x) := by
  unfold mass
  congr 1
  ext t
  change splice p (cons (x,t)) ∈ K ↔ splice (Fin.snoc p x) t ∈ K
  rw [splice_cons]

theorem measurable_next_mass (hK : IsCompact K) (p : Fin n → Tape) :
    Measurable fun x : Tape => mass μ K (Fin.snoc p x) := by
  simp_rw [← next_mass]
  exact measurable_measure_prodMk_left ((measurable_fiber hK p).preimage cons_measurable)

theorem tonelli (hK : IsCompact K) (p : Fin n → Tape) :
    mass μ K p = ∫⁻ x, mass μ K (Fin.snoc p x) ∂μ n := by
  have hm := measurable_fiber hK p
  change tail μ n (fiber K p) = _
  rw [← split_tail μ n, Measure.map_apply cons_measurable hm,
    Measure.prod_apply (hm.preimage cons_measurable)]
  simp_rw [next_mass]

theorem good_next (hK : IsCompact K) (p : Fin n → Tape) (hg : Good μ K p) :
    MeasurableSet {x : Tape | Good μ K (Fin.snoc p x)} ∧
    0 < μ n {x : Tape | Good μ K (Fin.snoc p x)} := by
  have hm := measurable_next_mass μ hK p
  refine ⟨measurableSet_lt measurable_const hm, ?_⟩
  rw [Good, tonelli μ hK, lintegral_pos_iff_support hm] at hg
  simpa only [Function.support, Good, pos_iff_ne_zero] using hg

end
end InvariantsUniversality.LeastSupports.GoodPrefix
