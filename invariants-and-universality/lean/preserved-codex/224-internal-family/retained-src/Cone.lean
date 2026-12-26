import OrbitLift

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open RMatching.Converse InvariantsUniversality.LeastSupports.GoodPrefix
namespace RMatching.Staged
noncomputable section

inductive Code
  | zero | succ | left | right | oracle
  | pair (f g : Code) | comp (f g : Code) | prec (f g : Code) | find (f : Code)

def tag : Code → ℕ
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .oracle => Nat.pair 4 0
  | .pair f g => Nat.pair 5 (Nat.pair (tag f) (tag g))
  | .comp f g => Nat.pair 6 (Nat.pair (tag f) (tag g))
  | .prec f g => Nat.pair 7 (Nat.pair (tag f) (tag g))
  | .find f => Nat.pair 8 (tag f)

instance codes : Countable Code := by
  have eq (f g : Code) : tag f = tag g ↔ f = g := by
    induction f generalizing g <;> cases g <;> simp [tag, Nat.pair_eq_pair, *]
  exact ⟨tag, fun {f g} => (eq f g).mp⟩

def run : Code → Tape → ℕ → Part ℕ
  | .zero, _, _ => 0
  | .succ, _, n => Part.some n.succ
  | .left, _, n => Part.some n.unpair.1
  | .right, _, n => Part.some n.unpair.2
  | .oracle, x, n => bits x n
  | .pair f g, x, n => Nat.pair <$> run f x n <*> run g x n
  | .comp f g, x, n => (run g x n).bind (run f x)
  | .prec f g, x, p => p.unpair.2.rec (run f x p.unpair.1) fun y ih =>
      ih.bind fun i => run g x (Nat.pair p.unpair.1 (Nat.pair y i))
  | .find f, x, n => Nat.rfind fun m => (fun t => t = 0) <$> run f x (Nat.pair n m)

theorem run_iff (x : Tape) (p : ℕ →. ℕ) :
    Nat.RecursiveIn {bits x} p ↔ ∃ c, run c x = p := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨.zero, rfl⟩
    | succ => exact ⟨.succ, rfl⟩
    | left => exact ⟨.left, rfl⟩
    | right => exact ⟨.right, rfl⟩
    | oracle g hg => exact ⟨.oracle, (mem_singleton_iff.mp hg).symm⟩
    | pair _ _ ih jh | comp _ _ ih jh | prec _ _ ih jh =>
      obtain ⟨f, rfl⟩ := ih
      obtain ⟨g, rfl⟩ := jh
      first | exact ⟨.pair f g, rfl⟩ | exact ⟨.comp f g, rfl⟩ | exact ⟨.prec f g, rfl⟩
    | rfind _ ih => obtain ⟨f, rfl⟩ := ih; exact ⟨.find f, rfl⟩
  · rintro ⟨c, rfl⟩
    induction c with
    | zero => exact .zero
    | succ => exact .succ
    | left => exact .left
    | right => exact .right
    | oracle => exact .oracle _ rfl
    | pair _ _ h k => exact .pair h k
    | comp _ _ h k => exact .comp h k
    | prec _ _ h k => exact .prec h k
    | find _ h => exact .rfind h

theorem meas_run (c : Code) (n k : ℕ) : Measurable fun x => k ∈ run c x n := by
  induction c generalizing n k with
  | zero | succ | left | right => simp only [run]; exact measurable_const
  | oracle =>
    simp only [run, bits, Part.mem_some_iff]
    exact (measurable_of_finite (fun b : Bool => k = b.toNat)).comp (measurable_pi_apply n)
  | pair f g hf hg =>
    change Measurable fun x => k ∈ ((run f x n).map Nat.pair).bind (fun h => (run g x n).map h)
    simp only [Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
    exact Measurable.exists fun i => (hf n i).and
      (Measurable.exists fun j => (hg n j).and measurable_const)
  | comp f g hf hg =>
    change Measurable fun x => k ∈ (run g x n).bind (run f x)
    simp only [Part.mem_bind_iff]
    exact Measurable.exists fun i => (hg n i).and (hf i k)
  | prec f g hf hg =>
    simp only [run]
    induction n.unpair.2 generalizing k with
    | zero => exact hf _ _
    | succ y ih =>
      simp only [Part.mem_bind_iff]
      exact Measurable.exists fun i => (ih i).and (hg _ k)
  | find f hf =>
    let h : Tape → ℕ →. Bool := fun x m =>
      Part.map (fun t => decide (t = 0)) (run f x (Nat.pair n m))
    change Measurable fun x => k ∈ Nat.rfind (h x)
    simp only [Nat.mem_rfind]
    simp only [h, Part.mem_map_iff]
    exact (Measurable.exists fun i => (hf _ i).and measurable_const).and
      (Measurable.forall fun m => measurable_const.imp
        (Measurable.exists fun i => (hf _ i).and measurable_const))

open Classical in
def output (c : Code) (y : Tape) : Tape := fun n => if 1 ∈ run c y n then true else false

theorem meas_output (c : Code) : Measurable (output c) :=
  measurable_pi_iff.mpr fun n => Measurable.ite (meas_run c n 1).setOf
    measurable_const measurable_const

theorem cover {x y : Tape} (h : degree x ≤ degree y) : ∃ c, output c y = x := by
  obtain ⟨c, hc⟩ := (run_iff _ _).mp ((degree_le _ _).mp h)
  refine ⟨c, ?_⟩
  funext i
  simp only [output, hc, bits, Part.mem_some_iff]
  cases x i <;> simp

theorem lower_countable (d : D) : {x : Tape | degree x ≤ d}.Countable := by
  induction d using Quotient.inductionOn with
  | _ y => exact (countable_range fun c => output c y).mono fun _ hx => cover hx

theorem reps_countable (d : D) : {x : Tape | degree x = d}.Countable :=
  (lower_countable d).mono fun _ hx => le_of_eq hx

theorem meas_le {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → Tape}
    (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {w | degree (x w) ≤ degree (y w)} := by
  have test (u v : Tape) : degree u ≤ degree v ↔
      ∃ c, ∀ n, ∃ b : Bool, u n = b ∧ b.toNat ∈ run c v n := by
    rw [degree_le, run_iff]
    simp only [exists_eq_left']
    exact exists_congr fun _ => ⟨fun h n => Part.eq_some_iff.mp (congrFun h n),
      fun h => funext fun n => Part.eq_some_iff.mpr (h n)⟩
  simp only [test, measurableSet_setOfPred]
  exact Measurable.exists fun c => Measurable.forall fun n => Measurable.exists fun b =>
    (measurableSet_setOfPred.mp (measurableSet_eq_fun ((measurable_pi_apply n).comp hx)
      measurable_const)).and ((meas_run c n b.toNat).comp hy)

theorem enumerated : ∃ f : ℕ → Tape → Tape, (∀ n, Measurable (f n)) ∧
    ∀ x y : Tape, degree x = degree y ↔ ∃ n, f n y = x := by
  classical
  have : Nonempty Code := ⟨.zero⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Code
  refine ⟨fun n y => if degree (output (e n) y) = degree y then output (e n) y else y,
    fun n => Measurable.ite ?_ (meas_output _) measurable_id, ?_⟩
  · simp only [le_antisymm_iff]
    exact (meas_le (meas_output _) measurable_id).inter (meas_le measurable_id (meas_output _))
  · intro x y
    constructor
    · intro h
      obtain ⟨c, hc⟩ := cover h.le
      obtain ⟨n, rfl⟩ := he c
      exact ⟨n, by simp [hc, h]⟩
    · rintro ⟨n, rfl⟩
      dsimp only
      split <;> first | assumption | rfl

instance diffuse : NullSingletonClass fair := by
  constructor
  intro x
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
  refine Filter.Eventually.of_forall fun n => ?_
  have h : {x} ⊆ Set.pi (↑(Finset.range n)) (fun i => {x i}) := by
    rintro _ rfl i _
    exact rfl
  refine (measure_mono h).trans ?_
  rw [fair, infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
  simp only [uniformOn_univ]
  simp

theorem avoids (a : Tape) (d : D) : ∀ᵐ r ∂fair, ¬ degree (interleave a r) ≤ d := by
  have h : ∀ᵐ r ∂fair, ¬ degree r ≤ d :=
    ae_iff.mpr (by simpa using (lower_countable d).measure_zero fair)
  exact h.mono fun r hr e => hr ((inter_le a r d).mp e).2

theorem common (a b : Tape)
    (major : ∀ (d : D) (z : Tape), 0 < fair {r | d ≤ degree (interleave z r)} → d ≤ degree z) :
    ∀ᵐ p ∂fair.prod fair, ∀ d : D, d ≤ degree (interleave a p.1) →
      d ≤ degree (interleave b p.2) → d ≤ degree b := by
  have test (c : Code) : ∀ᵐ p ∂fair.prod fair,
      degree (output c (interleave a p.1)) ≤ degree (interleave b p.2) →
      degree (output c (interleave a p.1)) ≤ degree b := by
    have hm : Measurable (fun p : Tape × Tape => output c (interleave a p.1)) :=
      (meas_output c).comp ((interleave_measurable a).comp measurable_fst)
    refine (ae_prod_iff_ae_ae ((meas_le hm ((interleave_measurable b).comp measurable_snd)).imp
      (meas_le hm measurable_const))).mpr (Filter.Eventually.of_forall fun x => ?_)
    let d := degree (output c (interleave a x))
    by_cases h : d ≤ degree b
    · exact Filter.Eventually.of_forall fun _ _ => h
    · have hz := nonpos_iff_eq_zero.mp (not_lt.mp (mt (major d b) h))
      exact ae_iff.mpr (measure_mono_null (fun _ hn => not_imp.mp hn |>.1) hz)
  refine (ae_all_iff.mpr test).mono fun p hp d hd => ?_
  induction d using Quotient.inductionOn with
  | _ x =>
    obtain ⟨c, rfl⟩ := cover (x := x) hd
    exact hp c

end
end RMatching.Staged
