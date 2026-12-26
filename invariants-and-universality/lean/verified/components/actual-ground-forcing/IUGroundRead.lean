import IUActualGroundForcing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
## Total readout of a ground relation

The input can be any subset of the carrier. In the numbered presentation,
a positive answer at any occurrence of a condition puts it in the input set.
Thus even an inconsistent tape for a repeated enumeration has a defined output.
No hypotheses about genericity or about the origin of the table enter here.
-/

noncomputable section

namespace IUActualGroundForcing

universe u

variable {M : ZFSet.{u}} (P : InternalForcing M)

/-- The relational image used to read one filter from another. -/
def readTable (T : ZFSet.{u}) (G : Set P.Conditions) : Set P.Conditions :=
  {p | ∃ q ∈ G, ZFSet.pair p.val q.val ∈ T}

theorem mem_readTable (T : ZFSet.{u}) (G : Set P.Conditions) (p : P.Conditions) :
    p ∈ readTable P T G ↔ ∃ q ∈ G, ZFSet.pair p.val q.val ∈ T := Iff.rfl

/-- Product measurability on sets of conditions. -/
theorem measurable_readTable [Countable P.Conditions] (T : ZFSet.{u}) :
    Measurable (readTable P T) := by
  refine measurable_set_iff.mpr fun p => ?_
  change Measurable fun G : Set P.Conditions => ∃ q, q ∈ G ∧ ZFSet.pair p.val q.val ∈ T
  exact Measurable.exists fun q => (measurable_set_mem q).and measurable_const

variable (e : ℕ → P.Conditions)

/-- Enumerations may repeat conditions, in particular when the forcing is finite. -/
def tapeSet (b : ℕ → Bool) : Set P.Conditions :=
  {p | ∃ i, e i = p ∧ b i = true}

open Classical in
def setTape (G : Set P.Conditions) (i : ℕ) : Bool := decide (e i ∈ G)

@[simp] theorem setTape_true (G : Set P.Conditions) (i : ℕ) :
    setTape P e G i = true ↔ e i ∈ G := by
  simp [setTape]

theorem tapeSet_setTape (he : Function.Surjective e) (G : Set P.Conditions) :
    tapeSet P e (setTape P e G) = G := by
  ext p
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact (setTape_true P e G i).mp hi
  · intro hp
    obtain ⟨i, rfl⟩ := he p
    exact ⟨i, rfl, (setTape_true P e G i).mpr hp⟩

/-- The map on Cantor space. Surjectivity of the numbering is only needed
for correctness on encoded subsets. -/
def readTape (T : ZFSet.{u}) (b : ℕ → Bool) : ℕ → Bool :=
  setTape P e (readTable P T (tapeSet P e b))

theorem readTape_setTape (he : Function.Surjective e) (T : ZFSet.{u}) (G : Set P.Conditions) :
    readTape P e T (setTape P e G) = setTape P e (readTable P T G) := by
  unfold readTape
  rw [tapeSet_setTape P e he G]

theorem readTape_true (T : ZFSet.{u}) (b : ℕ → Bool) (i : ℕ) :
    readTape P e T b i = true ↔ ∃ j, b j = true ∧ ZFSet.pair (e i).val (e j).val ∈ T := by
  rw [readTape, setTape_true, mem_readTable]
  constructor
  · rintro ⟨_, ⟨j, rfl, hb⟩, ht⟩
    exact ⟨j, hb, ht⟩
  · rintro ⟨j, hb, ht⟩
    exact ⟨e j, ⟨j, rfl, hb⟩, ht⟩

/-- A positive query is a countable union of positive input cylinders. -/
theorem readTape_cylinders (T : ZFSet.{u}) (i : ℕ) :
    {b | readTape P e T b i = true} =
      ⋃ j, ⋃ (_ : ZFSet.pair (e i).val (e j).val ∈ T), {b : ℕ → Bool | b j = true} := by
  ext b
  simp only [Set.mem_ofPred_eq, readTape_true, Set.mem_iUnion]
  exact exists_congr fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun ⟨h, hb⟩ => ⟨hb, h⟩⟩

theorem measurable_readTape (T : ZFSet.{u}) : Measurable (readTape P e T) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  change MeasurableSet {b | readTape P e T b i = true}
  rw [readTape_cylinders]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  exact (measurable_pi_apply (X := fun _ : ℕ => Bool) j) (measurableSet_singleton true)

/-- Explicitly for the topological Borel structures on Cantor space. -/
theorem borel_readTape (T : ZFSet.{u}) :
    @Measurable _ _ (borel (ℕ → Bool)) (borel (ℕ → Bool)) (readTape P e T) := by
  rw [← BorelSpace.measurable_eq]
  exact measurable_readTape P e T

/-- Ground subsets of the carrier, distinguished from all external subsets. -/
abbrev GroundPower := {S : ZFSet.{u} // S ∈ M ∧ S ⊆ P.carrier}

/-- Ground subsets of the Cartesian square. -/
abbrev GroundTable := {T : ZFSet.{u} // T ∈ M ∧ T ⊆ ZFSet.prod P.carrier P.carrier}

theorem countable_groundTable [Countable ↥(M : Set ZFSet)] : Countable (GroundTable P) := by
  let f : GroundTable P → ↥(M : Set ZFSet) := fun t => ⟨t.val, t.property.1⟩
  exact Function.Injective.countable (f := f) fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥(M : Set ZFSet) => x.val) h)

theorem countable_groundPower [Countable ↥(M : Set ZFSet)] : Countable (GroundPower P) := by
  let f : GroundPower P → ↥(M : Set ZFSet) := fun s => ⟨s.val, s.property.1⟩
  exact Function.Injective.countable (f := f) fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥(M : Set ZFSet) => x.val) h)

/-- Multiple ground codes can give the same map. -/
theorem countable_readTape [Countable (GroundTable P)] :
    (Set.range fun T : GroundTable P => readTape P e T.val).Countable :=
  Set.countable_range _

theorem countable_conditions [Countable ↥(M : Set ZFSet)] : Countable P.Conditions := by
  let f : P.Conditions → ↥M := fun p => ⟨p.val, P.down P.carrier_mem p.property⟩
  exact Function.Injective.countable (f := f) fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥M => x.val) h)

/-- Countability of the ground power set suffices for numbering conditions.
This says nothing about countability of the entire model. -/
theorem countable_conditions_of_groundPower [Countable (GroundPower P)]
    (h : ∀ x : ZFSet.{u}, x ∈ M → ({x} : ZFSet.{u}) ∈ M) : Countable P.Conditions := by
  let f : P.Conditions → GroundPower P := fun p =>
    ⟨{p.val}, h _ (P.down P.carrier_mem p.property), by
      intro x hx
      exact (ZFSet.mem_singleton.mp hx).symm ▸ p.property⟩
  exact Function.Injective.countable (f := f) fun _ _ he =>
    Subtype.ext (ZFSet.singleton_inj.mp (congrArg (fun s : GroundPower P => s.val) he))

/-- Given a generic filter, nonemptiness is automatic, so even a finite carrier
admits an enumeration indexed by all natural numbers. -/
theorem exists_numbering [Countable P.Conditions] {G : Set P.Conditions} (hG : Generic P G) :
    ∃ e : ℕ → P.Conditions, Function.Surjective e := by
  obtain ⟨p, _⟩ := hG.nonempty
  let : Nonempty P.Conditions := ⟨p⟩
  exact exists_surjective_nat _

theorem exists_numbering_of_groundPower [Countable (GroundPower P)] (B : GroundBase M)
    {G : Set P.Conditions} (hG : Generic P G) :
    ∃ e : ℕ → P.Conditions, Function.Surjective e := by
  let := countable_conditions_of_groundPower P (fun _ => B.singleton)
  exact exists_numbering P hG

end IUActualGroundForcing
