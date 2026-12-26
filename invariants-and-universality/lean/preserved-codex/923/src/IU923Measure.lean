import IU923Borel

/-! Finite tests for the mass of an analytic projection. -/
open Set MeasureTheory
open scoped ENNReal
namespace IU923

variable {A : Type}

def restrictTo (R : A → B → Prop) (u : B) (n : ℕ) : Set A :=
  {x | ∃ w : B, R x w ∧ ∀ i < n, w i ≤ u i}

theorem bound_witnesses [MeasurableSpace A] (μ : Measure A) (R : A → B → Prop) {d : ℝ≥0∞}
    (hd : d < μ {x | ∃ w, R x w}) :
    ∃ b : B, ∀ n, d < μ (restrictTo R b n) := by
  classical
  have step (n : ℕ) (u : B) (h : d < μ (restrictTo R u n)) :
      ∃ k, d < μ (restrictTo R (Function.update u n k) (n+1)) := by
    let S (k : ℕ) := {x | ∃ w, R x w ∧ (∀ i < n, w i ≤ u i) ∧ w n ≤ k}
    have hs : Monotone S := by
      rintro a b hab x ⟨w, hw, h₁, h₂⟩
      exact ⟨w, hw, h₁, h₂.trans hab⟩
    have sub : restrictTo R u n ⊆ ⋃ k, S k := by
      rintro x ⟨w, hw, hu⟩
      exact mem_iUnion.mpr ⟨w n, w, hw, hu, le_rfl⟩
    have hu := h.trans_le (measure_mono sub)
    rw [hs.measure_iUnion] at hu
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hu
    refine ⟨k, hk.trans_le (measure_mono ?_)⟩
    rintro x ⟨w, hw, h₁, h₂⟩
    refine ⟨w, hw, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · rw [Function.update_of_ne (ne_of_lt lt)]
      exact h₁ i lt
    · simpa only [Function.update_self] using h₂
  let T (n : ℕ) := {u : B // d < μ (restrictTo R u n)}
  have base : d < μ (restrictTo R (fun _ => 0) 0) :=
    hd.trans_le (measure_mono fun _ ⟨w, hw⟩ => ⟨w, hw, by simp⟩)
  let grow (n) (t : T n) : T (n + 1) :=
    ⟨Function.update t.val n (step n t.val t.property).choose,
      (step n t.val t.property).choose_spec⟩
  let u : ∀ n, T n := Nat.rec ⟨fun _ => 0, base⟩ grow
  let b : B := fun i => (u (i+1)).val i
  have stab (i n : ℕ) (hi : i < n) : (u n).val i = b i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hi ih =>
      change Function.update (u n).val n _ i = b i
      rw [Function.update_of_ne (ne_of_lt hi), ih]
  refine ⟨b, fun n => (u n).property.trans_le (measure_mono ?_)⟩
  rintro x ⟨w, hw, hu⟩
  exact ⟨w, hw, fun i hi => (hu i hi).trans_eq (stab i n hi)⟩

abbrev BoundString (b : B) (n : ℕ) := ∀ i : Fin n, Fin (b i + 1)

def pad {b : B} {n : ℕ} (v : BoundString b n) : B :=
  fun i => if hi : i < n then (v ⟨i, hi⟩).val else 0

def stage (t : PR) (c : A → B) (b : B) (n : ℕ) : Set A :=
  {x | ∃ v : BoundString b n, ∀ k : Fin (n+1),
    run t (Nat.pair (pre (c x) k) (pre (pad v) k)) = 0}

private theorem pre_congr {x y : B} {n : ℕ} (h : ∀ i < n, x i = y i) :
    pre x n = pre y n := by
  unfold pre
  exact congrArg Encodable.encode (congrArg List.ofFn (funext fun i => h i i.isLt))
theorem stage_iff {t : PR} {c : A → B} {b : B} {n : ℕ} {x : A} :
    x ∈ stage t c b n ↔ ∃ w : B, (∀ i, w i ≤ b i) ∧
      ∀ k ≤ n, run t (Nat.pair (pre (c x) k) (pre w k)) = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨pad v, fun i => ?_, fun k hk => hv ⟨k, Nat.lt_succ_of_le hk⟩⟩
    unfold pad
    split
    · exact Nat.le_of_lt_succ (v _).isLt
    · exact Nat.zero_le _
  · rintro ⟨w, hw, ht⟩
    let v : BoundString b n := fun i => ⟨w i, Nat.lt_succ_of_le (hw i)⟩
    refine ⟨v, fun k => ?_⟩
    have hk := Nat.le_of_lt_succ k.isLt
    have hp : pre (pad v) k = pre w k := pre_congr fun i hi => by
      simp only [pad, dite_eq_left (hi.trans_le hk), v]
    rw [hp]
    exact ht _ hk

theorem stage_clopen [TopologicalSpace A] {c : A → B} (hc : Continuous c)
    (t : PR) (b : B) (n : ℕ) : IsClopen (stage t c b n) := by
  unfold stage
  rw [ofPred_exists]
  refine isClopen_iUnion_of_finite fun v => ?_
  rw [ofPred_forall]
  refine isClopen_iInter_of_finite fun k => ?_
  exact (isClopen_discrete {m | run t (Nat.pair m (pre (pad v) k)) = 0}).preimage
    ((continuous_pre k).comp hc)

def accepts (t : PR) (c : A → B) (x : A) (w : B) : Prop :=
  ∀ k, run t (Nat.pair (pre (c x) k) (pre w k)) = 0

theorem stage_antitone (t : PR) (c : A → B) (b : B) : Antitone (stage t c b) := by
  intro n m h x hx
  obtain ⟨w, hw, he⟩ := stage_iff.mp hx
  exact stage_iff.mpr ⟨w, hw, fun k hk => he k (hk.trans h)⟩

theorem restrictTo_stage (t : PR) (c : A → B) (b : B) (n : ℕ) :
    restrictTo (accepts t c) b n ⊆ stage t c b n := by
  rintro x ⟨w, hw, hb⟩
  let v : BoundString b n := fun i => ⟨w i, Nat.lt_succ_of_le (hb i i.isLt)⟩
  refine ⟨v, fun k => ?_⟩
  have hp : pre (pad v) k = pre w k := pre_congr fun i hi => by
    simp only [pad, dite_eq_left (hi.trans_le (Nat.le_of_lt_succ k.isLt)), v]
  rw [hp]
  exact hw k

theorem iInter_stage (t : PR) (c : A → B) (b : B) :
    (⋂ n, stage t c b n) = {x | ∃ w : B, (∀ i, w i ≤ b i) ∧ accepts t c x w} := by
  ext x
  constructor
  · intro hx
    let V := ∀ i : ℕ, Fin (b i + 1)
    let d : V → B := fun v i => (v i).val
    have hcont : Continuous d := continuous_pi fun i =>
      continuous_of_discreteTopology.comp (continuous_apply i)
    let T (n : ℕ) : Set V :=
      {v | ∀ k ≤ n, run t (Nat.pair (pre (c x) k) (pre (d v) k)) = 0}
    have tcl (n) : IsClosed (T n) := by
      unfold T
      simp only [ofPred_forall]
      refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      exact (continuous_of_discreteTopology (f := fun m =>
        run t (Nat.pair (pre (c x) k) m))).comp ((continuous_pre k).comp hcont)
    have tne (n) : (T n).Nonempty := by
      obtain ⟨w, hw, ht⟩ := stage_iff.mp (mem_iInter.mp hx n)
      exact ⟨fun i => ⟨w i, Nat.lt_succ_of_le (hw i)⟩, ht⟩
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n _ h k hk => h k (Nat.le_succ_of_le hk)) tne (tcl 0).isCompact tcl
    exact ⟨d v, fun i => Nat.le_of_lt_succ (v i).isLt, fun k => mem_iInter.mp hv k k le_rfl⟩
  · rintro ⟨w, hw, ht⟩
    exact mem_iInter.mpr fun _ => stage_iff.mpr ⟨w, hw, fun k _ => ht k⟩

variable [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A]

theorem threshold_projection_iff (μ : Measure A) [IsFiniteMeasure μ] {c : A → B}
    (hc : Continuous c) (t : PR) (a : ℝ≥0∞) :
    a < μ {x | ∃ w, accepts t c x w} ↔
      ∃ (d : ℝ≥0∞) (b : B), a < d ∧ ∀ n, d < μ (stage t c b n) := by
  constructor
  · intro h
    obtain ⟨d, h₁, h₂⟩ := exists_between h
    obtain ⟨b, hb⟩ := bound_witnesses μ (accepts t c) h₂
    exact ⟨d, b, h₁, fun n => (hb n).trans_le (measure_mono (restrictTo_stage t c b n))⟩
  · rintro ⟨d, b, hd, h⟩
    have hle : d ≤ μ (⋂ n, stage t c b n) := by
      rw [(stage_antitone t c b).measure_iInter
        (fun n => (stage_clopen hc t b n).isClosed.measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      exact le_iInf fun n => (h n).le
    rw [iInter_stage] at hle
    exact hd.trans_le (hle.trans (measure_mono (by
      rintro x ⟨w, -, hw⟩
      exact ⟨w, hw⟩)))

theorem positive_projection_iff (μ : Measure A) [IsFiniteMeasure μ] {c : A → B}
    (hc : Continuous c) (t : PR) :
    0 < μ {x | ∃ w, accepts t c x w} ↔
      ∃ (k : ℕ) (b : B), ∀ n, (k : ℝ≥0∞)⁻¹ < μ (stage t c b n) := by
  rw [threshold_projection_iff μ hc]
  constructor
  · rintro ⟨d, b, hd, h⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hd.ne'
    exact ⟨k, b, fun n => hk.trans (h n)⟩
  · rintro ⟨k, b, h⟩
    exact ⟨_, b, ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k), h⟩

end IU923
