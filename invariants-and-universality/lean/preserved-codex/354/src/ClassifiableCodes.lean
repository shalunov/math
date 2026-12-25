import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Pairing

/-! Corollary 3.5.4, lines 447–449. All sequences have their original domain.
The set code uses the membership tests of Pins.countable_smooth with the actual
quotient enumeration. There is no extra possibility for the empty range. -/
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open scoped Classical
universe u
variable {X : Type u} [MeasurableSpace X]

theorem class_index (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    [Countable (Quotient F)] [Infinite (Quotient F)] :
    ∃ c : X → ℕ, ∃ r : ℕ → X, Measurable c ∧ Measurable r ∧ RightInverse r c ∧
      (∀ x y, F.r x y ↔ c x = c y) ∧
      ∀ i, MeasurableSet {x | c x = i} ∧ {x | c x = i} = {x | F.r x (r i)} := by
  obtain ⟨e⟩ : Nonempty (Quotient F ≃ ℕ) := inferInstance
  let c (x : X) := e (Quotient.mk F x)
  let r (i : ℕ) := (e.symm i).out
  have sec (i : ℕ) : c (r i) = i := by
    unfold c r
    rw [Quotient.out_eq, e.apply_symm_apply]
  have red (x y : X) : F.r x y ↔ c x = c y :=
    ⟨fun h => congrArg e (Quotient.sound h), fun h => Quotient.exact (e.injective h)⟩
  have fibre (i : ℕ) : {x | c x = i} = {x | F.r x (r i)} := by
    ext x
    simp only [mem_ofPred_eq,red,sec]
  have mf (i : ℕ) : MeasurableSet {x | c x = i} := by
    rw [fibre]
    exact mF.preimage (measurable_id.prodMk measurable_const)
  exact ⟨c,r,measurable_to_countable' mf,measurable_of_countable _,sec,red,
    fun i => ⟨mf i,fibre i⟩⟩

omit [MeasurableSpace X] in
/-- Exactly the nonempty sets are realized, including all finite nonempty sets. -/
theorem realized_class_ranges (c : X → ℕ) (r : ℕ → X) (sec : RightInverse r c) (s : Set ℕ) :
    (∃ a : ℕ → X, range (c ∘ a) = s) ↔ s.Nonempty := by
  constructor
  · rintro ⟨a,rfl⟩
    exact range_nonempty _
  · intro h
    obtain ⟨a,ha⟩ := (Set.to_countable s).exists_eq_range h
    exact ⟨r ∘ a, (congrArg Set.range (funext fun i => sec (a i))).trans ha.symm⟩

noncomputable def classHits (c : X → ℕ) (a : ℕ → X) (i : ℕ) : Bool :=
  decide (∃ j, c (a j) = i)

theorem classHits_measurable {c : X → ℕ} (mc : Measurable c) : Measurable (classHits c) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  change MeasurableSet {a : ℕ → X | classHits c a i = true}
  have eq : {a : ℕ → X | classHits c a i = true} = ⋃ j, {a | c (a j) = i} := by
    ext a
    simp only [classHits,mem_ofPred_eq,decide_eq_true_eq,mem_iUnion]
  rw [eq]
  exact MeasurableSet.iUnion fun j =>
    (mc.comp (measurable_pi_apply j)) (measurableSet_singleton i)

omit [MeasurableSpace X] in
theorem classHits_exact (c : X → ℕ) (a b : ℕ → X) :
    classHits c a = classHits c b ↔ range (c ∘ a) = range (c ∘ b) := by
  rw [funext_iff,Set.ext_iff]
  apply forall_congr'
  intro n
  rw [Bool.eq_iff_iff]
  simp only [classHits,decide_eq_true_eq,Set.mem_range,Function.comp_apply]

/-- One of two reserved labels at each coordinate. The first component of
the label recovers that coordinate, even after the ordering is forgotten. -/
def bitList (r : ℕ → X) (z : ℕ → Bool) (n : ℕ) := r (Nat.pair n (z n).toNat)

theorem bitList_measurable (r : ℕ → X) : Measurable (bitList r) := by
  refine measurable_pi_iff.mpr fun n => ?_
  exact (measurable_of_countable (fun b : Bool => r (Nat.pair n b.toNat))).comp
    (measurable_pi_apply n)

omit [MeasurableSpace X] in
theorem bitList_recovers (c : X → ℕ) (r : ℕ → X) (sec : RightInverse r c)
    (x y : ℕ → Bool) (h : range (c ∘ bitList r x) ⊆ range (c ∘ bitList r y)) : x = y := by
  funext n
  obtain ⟨k,hk⟩ := h (mem_range_self n)
  simp only [Function.comp_apply, bitList] at hk
  rw [sec _,sec _] at hk
  have he := congrArg Nat.unpair hk
  rw [Nat.unpair_pair, Nat.unpair_pair] at he
  obtain ⟨rfl, hb⟩ := Prod.mk.inj he
  have inj : Injective Bool.toNat := by
    intro a b
    cases a <;> cases b <;> simp
  exact inj hb.symm

/-- The ordered sequence of labels is a Borel invariant for the power. -/
theorem power_code (c : X → ℕ) (mc : Measurable c) :
    ∃ f : (ℕ → X) → ℕ → Bool, Measurable f ∧
      ∀ a b, (∀ i, c (a i) = c (b i)) ↔ f a = f b := by
  obtain ⟨e,me,inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → ℕ)
  exact ⟨fun a => e (c ∘ a),me.comp (measurable_pi_iff.mpr fun n =>
    mc.comp (measurable_pi_apply n)), fun _ _ =>
      ⟨fun h => congrArg e (funext h),fun h i => congrFun (inj h) i⟩⟩

#print axioms class_index
#print axioms realized_class_ranges
#print axioms classHits_measurable
#print axioms classHits_exact
#print axioms bitList_measurable
#print axioms bitList_recovers
#print axioms power_code
end InvariantsUniversality.HomogeneousHost
