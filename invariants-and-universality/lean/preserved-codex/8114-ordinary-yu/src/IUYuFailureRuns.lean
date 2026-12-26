import IUYuTailLaw

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

/-- A finite run is certified by k successive natural-number cuts in a
    single pair register. The position register counts bits already used. -/
def spanAt (b j : ℕ) := (((fun a : ℕ => a.unpair.2)^[j]) b).unpair.1
def position (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => position b j + spanAt b j

def runOK (t : Tape) (k b : ℕ) (r : Tape) :=
  ∀ j < k, tailAt (position b j) r ∈ firstFail t (spanAt b j)

def runs (t : Tape) (k : ℕ) : Set Tape := {r | ∃ b, runOK t k b r}

theorem pos_step (b j : ℕ) : position b (j+1) = position b j + spanAt b j := rfl

theorem pos_mono (b : ℕ) : Monotone (position b) :=
  monotone_nat_of_le_succ fun j => by rw [pos_step b j]; omega

theorem run_reads (t : Tape) (k b : ℕ) : Reads (position b k) (runOK t k b) := by
  intro y z he h j hj
  apply first_reads _ _ _ _ _ (h j hj)
  intro i hi
  have u := pos_mono b (show j+1 ≤ k from hj)
  rw [pos_step b j] at u
  exact he _ (by omega)

theorem span_succ (b j : ℕ) : spanAt b (j+1) = spanAt b.unpair.2 j := by
  rw [spanAt,Function.iterate_succ_apply]
  rfl

theorem pos_succ (b j : ℕ) : position b (j+1) = position b.unpair.2 j + b.unpair.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pos_step b (j+1),ih,span_succ,pos_step b.unpair.2 j]
    omega

theorem tail_tail (m n : ℕ) (r : Tape) : tailAt m (tailAt n r) = tailAt (m+n) r :=
  funext fun i => by simp [tailAt,add_assoc]

theorem run_succ (t : Tape) (k b : ℕ) (r : Tape) :
    runOK t (k+1) b r ↔ r ∈ firstFail t b.unpair.1 ∧
      runOK t k b.unpair.2 (tailAt b.unpair.1 r) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
    have u := h (j+1) (Nat.succ_lt_succ hj)
    rw [tail_tail]
    rwa [pos_succ,span_succ] at u
  · rintro ⟨h,g⟩ (_|j) hj
    · exact h
    rw [pos_succ,span_succ,← tail_tail]
    exact g j (Nat.lt_of_succ_lt_succ hj)

theorem runs_zero (t : Tape) : runs t 0 = univ := by simp [runs,runOK]
theorem runs_next (t : Tape) (k : ℕ) :
    runs t (k+1) = ⋃ n, firstFail t n ∩ tailAt n ⁻¹' runs t k := by
  ext r
  simp only [runs,mem_ofPred_eq,run_succ,mem_iUnion,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨b,h,g⟩
    exact ⟨_,h,_,g⟩
  · rintro ⟨n,h,b,g⟩
    exact ⟨Nat.pair n b,by simpa only [Nat.unpair_pair] using And.intro h g⟩

theorem runs_meas (t : Tape) (k : ℕ) : MeasurableSet (runs t k) := by
  induction k with
  | zero => rw [runs_zero]; exact MeasurableSet.univ
  | succ k ih =>
    rw [runs_next]
    exact MeasurableSet.iUnion fun n => (first_meas t n).inter (ih.preimage (tail_meas n))

theorem runs_mass (t : Tape) (k : ℕ) :
    fairHaar (runs t k) = fairHaar (treeBody t)ᶜ ^ k := by
  induction k with
  | zero => simp [runs_zero]
  | succ k ih =>
    have hdis : Pairwise (Function.onFun Disjoint
        (fun n => firstFail t n ∩ tailAt n ⁻¹' runs t k)) :=
      fun _ _ ne => (first_disjoint t ne).mono inter_subset_left inter_subset_left
    rw [runs_next,measure_iUnion hdis (fun n =>
      (first_meas t n).inter ((runs_meas t k).preimage (tail_meas n)))]
    simp_rw [fun n => after_read (first_reads t n) (runs_meas t k)]
    rw [ENNReal.tsum_mul_right,← measure_iUnion (first_disjoint t) (first_meas t),
      first_union,ih,pow_succ']

theorem runs_of_miss {t r : Tape} (h : ∀ n, tailAt n r ∉ treeBody t) (k : ℕ) :
    r ∈ runs t k := by
  induction k generalizing r with
  | zero => simp [runs_zero]
  | succ k ih =>
    have h0 : r ∈ (treeBody t)ᶜ := h 0
    rw [← first_union] at h0
    obtain ⟨n,hn⟩ := mem_iUnion.mp h0
    rw [runs_next]
    exact mem_iUnion.mpr ⟨n,hn,ih (r:=tailAt n r) (fun m => by rw [tail_tail]; exact h _)⟩

theorem run_rates (t : Tape) (ht : 0 < fairHaar (treeBody t)) :
    ∃ d : ℕ, ∀ n, fairHaar (runs t (d*(n+1))) ≤ fairTestBudget n := by
  have hm : fairHaar (treeBody t)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (treeBody_compact t).measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ht.ne'
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm
  obtain ⟨d,hd⟩ := (hl.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < 2⁻¹ from ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top))).exists
  refine ⟨d,fun n => ?_⟩
  rw [runs_mass,pow_mul]
  exact pow_le_pow_left' hd.le _

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
