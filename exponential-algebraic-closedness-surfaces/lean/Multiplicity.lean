module
public import Poles
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι : Type}

theorem differentiate_sum (s : Finset ι) {b p : ι → ℂ → ℂ}
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) (hp : ∀ i ∈ s, MeromorphicAt (p i) 0) :
    deriv (exponentialSum s b p) =ᶠ[𝓝[≠] (0 : ℂ)]
      exponentialSum s (fun i => deriv (b i) + b i * deriv (p i)) p := by
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i ∈ s,
      HasDerivAt (term (b i) (p i)) (term (deriv (b i) + b i * deriv (p i)) (p i) z) z := by
    rw [s.eventually_all]
    intro i hi
    filter_upwards [(hb i hi).eventually_analyticAt,(hp i hi).eventually_analyticAt] with z hz hz'
    exact term_deriv hz hz'
  filter_upwards [hd] with z hz
  unfold exponentialSum
  rw [Finset.sum_apply]
  exact (HasDerivAt.sum hz).deriv

theorem pivot_equation [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (b p : ι → ℂ → ℂ) {z : ℂ} (hb : AnalyticAt ℂ (b a) z) (hn : b a z ≠ 0) :
    exponentialSum (insert a s) b p =ᶠ[𝓝 z]
      term (b a) (p a) * (1 + exponentialSum s (fun i => b i / b a) (fun i => p i - p a)) := by
  filter_upwards [hb.continuousAt.eventually_ne hn] with w hw
  simp only [exponentialSum,Finset.sum_insert ha,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,
    Pi.one_apply,mul_add,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,Pi.div_apply,Pi.sub_apply,Complex.exp_sub]
  have h := Complex.exp_ne_zero (p a w)
  field_simp

/-- At most N-1 zeros counted locally at any one point on a sufficiently
small punctured disk. Coefficients are meromorphic germs and differences
of the grouped phases have poles. -/
theorem multiplicity (s : Finset ι) (b p : ι → ℂ → ℂ) (hs : s.Nonempty)
    (hb : ∀ i ∈ s, UnitGerm (b i)) (hp : ∀ i ∈ s, MeromorphicAt (p i) 0)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → polar (p i - p j)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), analyticOrderAt (exponentialSum s b p) z < s.card := by
  classical
  induction s using Finset.induction_on generalizing b p with
  | empty => simp at hs
  | @insert a s ha ih =>
    have hba := hb a (Finset.mem_insert_self _ _)
    have hpa := hp a (Finset.mem_insert_self _ _)
    have aok : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (b a) z ∧
        AnalyticAt ℂ (p a) z ∧ b a z ≠ 0 :=
      hba.1.eventually_analyticAt.and (hpa.eventually_analyticAt.and hba.2)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · filter_upwards [aok] with z hz
      simp only [exponentialSum,Finset.sum_insert ha,Finset.sum_empty,add_zero,
        Finset.card_insert_of_notMem ha,Finset.card_empty,zero_add,Nat.cast_one]
      rw [analyticOrderAt_eq_zero.mpr (Or.inr
        (show term (b a) (p a) z ≠ 0 from mul_ne_zero hz.2.2 (Complex.exp_ne_zero _)))]
      exact zero_lt_one
    let u := fun i => b i / b a
    let q := fun i => p i - p a
    let c := fun i => deriv (u i) + u i * deriv (q i)
    have hu (i) (hi : i ∈ s) : UnitGerm (u i) := (hb i (Finset.mem_insert_of_mem hi)).div hba
    have hq (i) (hi : i ∈ s) : MeromorphicAt (q i) 0 :=
      (hp i (Finset.mem_insert_of_mem hi)).sub hpa
    have hc (i) (hi : i ∈ s) : UnitGerm (c i) :=
      pivot_derivative (hu i hi) (hq i hi) (sep i (Finset.mem_insert_of_mem hi)
        a (Finset.mem_insert_self _ _) (by rintro rfl; exact ha hi))
    have hsep (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≠ j) : polar (q i - q j) := by
      rw [show q i - q j = p i - p j from sub_sub_sub_cancel_right ..]
      exact sep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hu' := fun i hi => (hu i hi).1
    have hder := differentiate_sum s hu' hq
    filter_upwards [aok,ih c q hne hc hq hsep,sum_regular s hu' hq,
      eventually_eventually_nhdsWithin.mpr hder,self_mem_nhdsWithin] with z hz hi hg hdz hne0
    have h := remove_pivot (hz.1.mul hz.2.1.cexp) (mul_ne_zero hz.2.2 (Complex.exp_ne_zero _))
      hg (pivot_equation ha b p hz.1 hz.2.2)
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    apply lt_of_le_of_lt h
    have hd : analyticOrderAt (deriv (exponentialSum s u q)) z = analyticOrderAt (exponentialSum s c q) z := by
      apply analyticOrderAt_congr
      rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hne0)] at hdz
      exact hdz
    rw [hd]
    lift analyticOrderAt (exponentialSum s c q) z to ℕ using ne_top_of_lt hi with r hr
    exact_mod_cast Nat.add_lt_add_right (ENat.natCast_lt_natCast.mp hi) 1
end EAC.ResultI
end
