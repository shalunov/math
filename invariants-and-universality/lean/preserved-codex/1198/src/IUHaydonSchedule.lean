import IUHaydonClosed
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-! CH scheduling for the Haydon null-set requirement. The calendar can
be fixed before the spaces are constructed, since it uses only ordinal
indices and codes on the countable tree of finite sequences. -/

open Set MeasureTheory MeasurableSpace TopologicalSpace Cardinal
open scoped Ordinal

namespace Haydon

/-- Every node carries one of three operation tags or a generator index. -/
abbrev BorelCode := List ℕ → ℕ

private def node (tag : ℕ) (children : ℕ → BorelCode) : BorelCode
  | [] => tag
  | n :: p => children n p

private def branch (c : BorelCode) (n : ℕ) : BorelCode := fun p => c (n :: p)

variable {X : Type*}

/-- A derivation interprets only the well-founded part of a labeled tree.
No totality claim about arbitrary codes is needed. -/
private inductive Reads (g : ℕ → Set X) : BorelCode → Set X → Prop
  | empty {c} (tag : c [] = 0) : Reads g c ∅
  | compl {c S} (tag : c [] = 1) (sub : Reads g (branch c 0) S) : Reads g c Sᶜ
  | union {c} {S : ℕ → Set X} (tag : c [] = 2) (subs : ∀ n, Reads g (branch c n) (S n)) :
      Reads g c (⋃ n, S n)
  | basic {c n} (tag : c [] = n + 3) : Reads g c (g n)

private theorem reads_unique {g : ℕ → Set X} {c S T}
    (h : Reads g c S) (k : Reads g c T) : S = T := by
  induction h generalizing T with
  | empty ht =>
      cases k <;> first | rfl | omega
  | compl ht _ ih =>
      cases k with
      | compl _ h' => exact congrArg (fun U : Set X => Uᶜ) (ih h')
      | _ => omega
  | union ht _ ih =>
      cases k with
      | union _ h' => exact congrArg Set.iUnion (funext fun n => ih n (h' n))
      | _ => omega
  | @basic c n ht =>
      cases k with
      | @basic m hu => exact congrArg g (by omega)
      | _ => omega

private theorem has_code [MeasurableSpace X] [CountablyGenerated X]
    (S : Set X) (hS : MeasurableSet S) :
    ∃ c, Reads (natGeneratingSequence X) c S := by
  let g := natGeneratingSequence X
  have hg : MeasurableSet[MeasurableSpace.generateFrom (range g)] S := by
    rwa [show MeasurableSpace.generateFrom (range g) = _ from generateFrom_natGeneratingSequence X]
  refine generateFrom_induction (range g) (fun s _ => ∃ c, Reads g c s) ?_ ?_ ?_ ?_ S hg
  · rintro _ ⟨n, rfl⟩ _
    exact ⟨fun _ => n + 3, .basic rfl⟩
  · exact ⟨fun _ => 0, .empty rfl⟩
  · rintro _ _ ⟨c, hc⟩
    exact ⟨node 1 (fun _ => c), .compl rfl hc⟩
  · intro s _ hs
    choose c hc using hs
    exact ⟨node 2 c, .union rfl hc⟩

/-- A single countably generated measurable space needs at most continuum
many codes. This applies in particular to second countable Borel spaces. -/
theorem exists_borel_coding (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    Nonempty ({S : Set X // MeasurableSet S} ↪ BorelCode) := by
  choose c hc using fun S : {S : Set X // MeasurableSet S} => has_code S.1 S.2
  refine ⟨⟨c, fun S T he => Subtype.ext (reads_unique (hc S) ?_)⟩⟩
  rw [he]
  exact hc T

/-- Indices of the countable stages. -/
abbrev CountableStage := Set.Iio (ω₁ : Ordinal.{0})

/-- Calendar slots are distinct for each stage/code pair. -/
theorem exists_code_schedule (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Nonempty ((CountableStage × BorelCode) ↪ CountableStage) := by
  apply (Cardinal.le_def _ _).mp
  have hc : #BorelCode = 𝔠 := by
    rw [show BorelCode = (List ℕ → ℕ) from rfl, mk_arrow, mk_list_eq_aleph0, mk_nat,
      lift_aleph0, aleph0_power_aleph0]
  have hs : #CountableStage = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
    rw [CountableStage, mk_Iio_ordinal, Ordinal.card_omega]
  rw [mk_prod, hc, ch, hs, lift_uzero, lift_aleph, Cardinal.mul_eq_self (aleph0_le_aleph _)]


/-- A request records both its stage and its Borel null set. -/
abbrev NullRequest {Y : CountableStage → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) :=
  Σ i : CountableStage, {S : Set (Y i) // MeasurableSet S ∧ μ i S = 0}

/-- Use the fixed calendar to schedule all Borel null sets of a family of
second countable stages, with no identification of distinct requests. -/
theorem exists_null_schedule (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {Y : CountableStage → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, BorelSpace (Y i)] (μ : ∀ i, Measure (Y i)) :
    Nonempty (NullRequest μ ↪ CountableStage) := by
  obtain ⟨calendar⟩ := exists_code_schedule ch
  let code := fun i => (exists_borel_coding (Y i)).some
  refine ⟨⟨fun r => calendar (r.1, code r.1 ⟨r.2.1, r.2.2.1⟩), ?_⟩⟩
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  obtain ⟨hij, hs⟩ := Prod.mk.inj (calendar.injective he)
  dsimp only at hij hs
  subst j
  have hst : s = t := Subtype.ext (Subtype.mk.inj ((code i).injective hs))
  exact congrArg (Sigma.mk i) hst

/-- At every countable stage only countably many requests have come due. -/
theorem countable_due {R : Type*} (schedule : R ↪ CountableStage) (α : CountableStage) :
    Countable {r : R // schedule r ≤ α} := by
  have h : (Iic α.1).Countable := by
    rw [← Iio_insert]
    exact (countable_Iio_of_lt_omega_one α.2).insert _
  let _ := h.to_subtype
  let f : {r : R // schedule r ≤ α} → Iic α.1 := fun r => ⟨(schedule r.1).1, r.2⟩
  exact Function.Injective.countable (f := f) fun _ _ he =>
    Subtype.ext (schedule.injective (Subtype.ext (Subtype.mk.inj he)))


/-- On a family of stages with measure-preserving projections, each set of
measure zero has all its pullbacks avoided from some countable stage on.
Only requests from already available stages are used to choose each F. -/
theorem exists_scheduled_closed_family (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {Y : CountableStage → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (p : ∀ i j, i ≤ j → C(Y j, Y i)) (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hμ : ∀ i j h, (μ j).map (p i j h) = μ i) :
    ∃ F : ∀ i, Set (Y i),
      (∀ i, IsClosed (F i) ∧ IsNowhereDense (F i) ∧ 3 / 4 ≤ μ i (F i)) ∧
      ∀ i (S : Set (Y i)), μ i S = 0 → ∃ (j : CountableStage) (hij : i ≤ j), ∀ k (hjk : j ≤ k),
        Disjoint (F k) (p i k (hij.trans hjk) ⁻¹' S) := by
  obtain ⟨schedule⟩ := exists_null_schedule ch μ
  have step (k : CountableStage) :
      ∃ F : Set (Y k), IsClosed F ∧ IsNowhereDense F ∧ 3 / 4 ≤ μ k F ∧
        ∀ r : NullRequest μ, schedule r ≤ k → ∀ h : r.1 ≤ k,
          Disjoint F (p r.1 k h ⁻¹' r.2.1) := by
    let _ := countable_due schedule k
    let D := {r : {r : NullRequest μ // schedule r ≤ k} // r.1.1 ≤ k}
    let N : D → Set (Y k) := fun r => p r.1.1.1 k r.2 ⁻¹' r.1.1.2.1
    have hN : ∀ r, μ k (N r) = 0 := by
      rintro ⟨⟨⟨i, S, hs, hz⟩, _⟩, h⟩
      change μ k (p i k h ⁻¹' S) = 0
      rw [← Measure.map_apply (p i k h).continuous.measurable hs, hμ, hz]
    obtain ⟨F, hf, hn, hm, ha⟩ := exists_closed_avoiding (μ k) N hN
    exact ⟨F, hf, hn, hm, fun r hr h => ha ⟨⟨r, hr⟩, h⟩⟩
  choose F hf hn hm ha using step
  refine ⟨F, fun i => ⟨hf i, hn i, hm i⟩, ?_⟩
  intro i S hz
  obtain ⟨T, hst, ht, hzero⟩ := exists_measurable_superset_of_null hz
  let r : NullRequest μ := ⟨i, T, ht, hzero⟩
  refine ⟨max i (schedule r), le_max_left _ _, fun k h => ?_⟩
  exact (ha k r ((le_max_right _ _).trans h) ((le_max_left _ _).trans h)).mono_right
    (preimage_mono hst)

#print axioms exists_borel_coding
#print axioms exists_code_schedule
#print axioms exists_null_schedule
#print axioms countable_due
#print axioms exists_scheduled_closed_family

end Haydon
