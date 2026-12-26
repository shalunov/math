import IUPrintedDegreeLaws855Fused
import LNEnumerate

/-!
# §10.7.2  Recovering the fixed input

The only upstream premise is the total, single-record finite readout at the
public arithmetic address. The bank of unary maps depends on the prescribed
class enumeration alone. The final proposition `Payload1072` states the
consumer interface independently of the premise.
-/

noncomputable section

namespace IU1072Payload

open Set MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
  (ae_of_arbitrary_small_decoder_failure)

/-- Each instruction gives the readout index, the child's leading bit and its
finite tag. The table is indexed by a prefix of the *tagged* parent. -/
abbrev PrefixTable (n : ℕ) := (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ

def tableChild (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n)
    (s : Fin 64) (p : Cantor) : Cantor :=
  let a := T (fun i => p i.val) s
  taggedPhysicalRecord a.2.1 a.2.2 (θ a.1 (stripPhysicalTag p))

theorem tableChild_tagged (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n)
    (s : Fin 64) (l : Bool) (t : ℕ) (p : Cantor) :
    tableChild θ T s (taggedPhysicalRecord l t p) =
      let a := T (fun i => taggedPhysicalRecord l t p i.val) s
      taggedPhysicalRecord a.2.1 a.2.2 (θ a.1 p) := by
  simp only [tableChild, stripPhysicalTag_exact]

theorem measurable_tableChild {θ : ℕ → Cantor → Cantor} (mθ : ∀ j, Measurable (θ j))
    {n : ℕ} (T : PrefixTable n) (s : Fin 64) : Measurable (tableChild θ T s) := by
  have mp : Measurable (fun p : Cantor => fun i : Fin n => p i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have ma : Measurable (fun p : Cantor => T (fun i => p i.val) s) :=
    (measurable_of_countable (fun u => T u s)).comp mp
  exact taggedPhysicalRecord_measurable ma.snd.fst ma.snd.snd
    (measurable_record_index_dispatch ma.fst (fun j p => θ j (stripPhysicalTag p))
      (fun j => (mθ j).comp stripPhysicalTag_measurable))

/-- All 64 replies are total. The public vote requires 33 matches.
A tie receives the fixed default bit. -/
def tableVote (v : Fin 64 → Bool) : Bool :=
  (majorityVote (fun s => some (v s))).getD false

def tableQuery (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n) :
    ℕ → Cantor → Cantor → Bool
  | 0, p, q => Bool.xor (p 0) (q 0)
  | k + 1, p, q => tableVote fun s =>
      tableQuery θ T k (tableChild θ T s p) (tableChild θ T s q)

def tableEvaluator (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n)
    (p q : Cantor) : Cantor :=
  fun k => tableQuery θ T k p q

theorem measurable_tableEvaluator {θ : ℕ → Cantor → Cantor}
    (mθ : ∀ j, Measurable (θ j)) {n : ℕ} (T : PrefixTable n) :
    Measurable (fun pq : Cantor × Cantor => tableEvaluator θ T pq.1 pq.2) := by
  apply measurable_pi_iff.mpr
  intro k
  change Measurable (fun pq : Cantor × Cantor => tableQuery θ T k pq.1 pq.2)
  induction k with
  | zero =>
    have m0 : Measurable (fun p : Cantor => p 0) := measurable_pi_apply 0
    exact (measurable_of_countable (fun a : Bool × Bool => Bool.xor a.1 a.2)).comp
      ((m0.comp measurable_fst).prodMk (m0.comp measurable_snd))
  | succ k ih =>
    have mv : Measurable (fun pq : Cantor × Cantor => fun s : Fin 64 =>
        tableQuery θ T k (tableChild θ T s pq.1) (tableChild θ T s pq.2)) := by
      apply measurable_pi_iff.mpr
      intro s
      have ms := measurable_tableChild mθ T s
      exact ih.comp ((ms.comp measurable_fst).prodMk (ms.comp measurable_snd))
    exact (measurable_of_countable tableVote).comp mv

/-- Even on malformed input the table consults only finitely many readouts. -/
def selectedIndices {n : ℕ} (T : PrefixTable n) : Set ℕ :=
  Set.range (fun a : (Fin n → Bool) × Fin 64 => (T a.1 a.2).1)

theorem selectedIndices_finite {n : ℕ} (T : PrefixTable n) :
    (selectedIndices T).Finite :=
  Set.finite_range _

theorem tableEvaluator_congr {n : ℕ} (T : PrefixTable n) {θ η : ℕ → Cantor → Cantor}
    (h : ∀ j ∈ selectedIndices T, θ j = η j) (p q : Cantor) :
    tableEvaluator θ T p q = tableEvaluator η T p q := by
  have child (s : Fin 64) (x : Cantor) : tableChild θ T s x = tableChild η T s x := by
    have hj := h (T (fun i => x i.val) s).1 ⟨(fun i => x i.val, s), rfl⟩
    simp only [tableChild, hj]
  funext k
  change tableQuery θ T k p q = tableQuery η T k p q
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    rw [tableQuery, tableQuery]
    apply congrArg tableVote
    funext s
    rw [child, child, ih]

/-- The source bit of the tag is taken at the identity column of row zero. -/
def rootLead (w : Cantor) : Bool :=
  w (physicalArithmeticAddress.symm (0, 1))

def taggedRoot (R : Cantor → Cantor) (tag : Cantor → ℕ) (w : Cantor) : Cantor :=
  taggedPhysicalRecord (rootLead w) (tag w) (R w)

/-- §10.7.1, restricted to one record and total Borel readouts. The table
is chosen before the row mask. Its inputs are just the two tagged records.
All bits must be correct off the same exceptional set for that mask. -/
def PrintedFiniteReadout : Prop :=
  ∀ (θ : ℕ → Cantor → Cantor), (∀ j, Measurable (θ j)) →
  ∀ (R : Cantor → Cantor), Measurable R →
  ∀ (G : Set Cantor), MeasurableSet G → fairHaar Gᶜ = 0 →
    (∀ u, {w | w ∈ G ∧ R w = u}.Countable) →
    (∀ s : Fin 64, ∀ᵐ w ∂fairHaar, ∃ j, θ j (R w) =
      R (physicalFreeGroupChild physicalArithmeticAddress (physicalLetterDigits.symm s) w)) →
    ∃ tag : Cantor → ℕ, Measurable tag ∧ Set.InjOn (taggedRoot R tag) G ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
      ∃ n, ∃ T : PrefixTable n, ∀ c : PhysicalRowMask, ∃ E : Set Cantor,
        MeasurableSet E ∧ fairHaar E ≤ 4 * ENNReal.ofReal δ ∧
        ∀ w ∉ E, ∀ k, tableEvaluator θ T (taggedRoot R tag w)
          (taggedRoot R tag (physicalRosterMask physicalArithmeticAddress c w)) k =
          physicalRosterMaskBit c k

variable {Y : Set Cantor}

/-- Repetitions are allowed. A single slot gives the identity on the whole domain. -/
structure PrescribedClassReadouts (F : Y → Y → Prop) (θ : ℕ → Y → Y) : Prop where
  measurable : ∀ j, Measurable (θ j)
  enumerates : ∀ y z, F y z ↔ ∃ j, θ j y = z
  identity : ∃ j, θ j = id

theorem exists_prescribedClassReadouts (mY : MeasurableSet Y)
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable) :
    ∃ θ : ℕ → Y → Y, PrescribedClassReadouts F θ := by
  let : StandardBorelSpace Y := mY.standardBorel
  obtain ⟨e, me, he⟩ := LusinNovikov.exists_total_borel_enumerator mF cF
    (fun y => ⟨y, hF.refl y⟩)
  let θ : ℕ → Y → Y := fun n => Nat.casesOn n id e
  refine ⟨θ, ?_, ?_, 0, rfl⟩
  · intro j
    cases j with
    | zero => exact measurable_id
    | succ n => exact me n
  · intro y z
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (he y z).mp h
      exact ⟨j + 1, hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero =>
        change y = z at hj
        exact hj ▸ hF.refl y
      | succ n => exact (he y z).mpr ⟨n, hj⟩

/-- The default is a Cantor tape, so this also works for the empty Borel subset. -/
def extendReadouts (θ : ℕ → Y → Y) (j : ℕ) (p : Cantor) : Cantor :=
  if h : p ∈ Y then (θ j ⟨p, h⟩).val else fun _ => false

@[simp] theorem extendReadouts_val (θ : ℕ → Y → Y) (j : ℕ) (y : Y) :
    extendReadouts θ j y.val = (θ j y).val := by
  simp only [extendReadouts, dite_eq_left y.property]

theorem measurable_extendReadouts (mY : MeasurableSet Y)
    {θ : ℕ → Y → Y} (mθ : ∀ j, Measurable (θ j)) (j : ℕ) :
    Measurable (extendReadouts θ j) := by
  have hin : Measurable (fun y : Y => (θ j y).val) :=
    measurable_subtype_coe.comp (mθ j)
  have hout : Measurable (fun _ : (Yᶜ : Set Cantor) => fun _ : ℕ => false) :=
    measurable_const
  exact hin.dite hout mY

/-- Read the word in order, so that adding a letter at the front precomposes. -/
def readWord (θ : ℕ → Y → Y) : List ℕ → Y → Y
  | [], y => y
  | j :: js, y => readWord θ js (θ j y)

theorem measurable_readWord {θ : ℕ → Y → Y} (mθ : ∀ j, Measurable (θ j))
    (js : List ℕ) : Measurable (readWord θ js) := by
  induction js with
  | nil => exact measurable_id
  | cons j js ih => exact ih.comp (mθ j)

/-- A code consists entirely of finite data, with the table indexed by its
actual prefix length. The last list is an arbitrary word of precompositions. -/
structure UnaryCode where
  width : ℕ
  table : PrefixTable width
  first : Bool × ℕ
  second : Bool × ℕ
  index : ℕ
  word : List ℕ

instance : Countable UnaryCode := by
  let D := (Σ n, PrefixTable n) × (Bool × ℕ) × (Bool × ℕ) × ℕ × List ℕ
  let pack : UnaryCode → D :=
    fun a => (⟨a.width, a.table⟩, a.first, a.second, a.index, a.word)
  let unpack : D → UnaryCode :=
    fun ⟨⟨n, T⟩, l, r, j, js⟩ => ⟨n, T, l, r, j, js⟩
  have h : Function.LeftInverse unpack pack := fun _ => rfl
  exact h.injective.countable

instance : Nonempty UnaryCode :=
  ⟨⟨0, fun _ _ => (0, false, 0), (false, 0), (false, 0), 0, []⟩⟩

/-- Fix one numbering even before choosing a relation or its readouts. -/
def codeAt : ℕ → UnaryCode := (exists_surjective_nat UnaryCode).choose

theorem codeAt_surjective : Function.Surjective codeAt :=
  (exists_surjective_nat UnaryCode).choose_spec

/-- Run a finite word, use the resulting record and its specified classmate
as the two roots, attach the two constant tags, and evaluate the table. -/
def evalCode (θ : ℕ → Y → Y) (a : UnaryCode) (y : Y) : Cantor :=
  let z := readWord θ a.word y
  tableEvaluator (extendReadouts θ) a.table
    (taggedPhysicalRecord a.first.1 a.first.2 z.val)
    (taggedPhysicalRecord a.second.1 a.second.2 (θ a.index z).val)

def printedUnaryFamily (θ : ℕ → Y → Y) (i : ℕ) : Y → Cantor :=
  evalCode θ (codeAt i)

theorem printedUnaryFamily_range (θ : ℕ → Y → Y) :
    Set.range (printedUnaryFamily θ) = Set.range (evalCode θ) := by
  ext ψ
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨codeAt i, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ := codeAt_surjective a
    exact ⟨i, rfl⟩

/-- Every choice of table, leading bits, tags, second readout and word
has a single index that works as a function on all of Y. -/
theorem printedUnaryFamily_covers (θ : ℕ → Y → Y) {n : ℕ} (T : PrefixTable n)
    (l r : Bool × ℕ) (j : ℕ) (js : List ℕ) :
    ∃ i, ∀ y : Y, printedUnaryFamily θ i y =
      tableEvaluator (extendReadouts θ) T
        (taggedPhysicalRecord l.1 l.2 (readWord θ js y).val)
        (taggedPhysicalRecord r.1 r.2 (θ j (readWord θ js y)).val) := by
  obtain ⟨i, hi⟩ := codeAt_surjective ⟨n, T, l, r, j, js⟩
  refine ⟨i, fun y => ?_⟩
  rw [printedUnaryFamily, hi]
  rfl

theorem measurable_evalCode (mY : MeasurableSet Y)
    {θ : ℕ → Y → Y} (mθ : ∀ j, Measurable (θ j)) (a : UnaryCode) :
    Measurable (evalCode θ a) := by
  have mz := measurable_readWord mθ a.word
  have mp : Measurable (fun y : Y =>
      taggedPhysicalRecord a.first.1 a.first.2 (readWord θ a.word y).val) :=
    taggedPhysicalRecord_measurable measurable_const measurable_const
      (measurable_subtype_coe.comp mz)
  have mq : Measurable (fun y : Y =>
      taggedPhysicalRecord a.second.1 a.second.2 (θ a.index (readWord θ a.word y)).val) :=
    taggedPhysicalRecord_measurable measurable_const measurable_const
      (measurable_subtype_coe.comp ((mθ a.index).comp mz))
  exact (measurable_tableEvaluator (measurable_extendReadouts mY mθ) a.table).comp
    (mp.prodMk mq)

theorem measurable_printedUnaryFamily (mY : MeasurableSet Y)
    {θ : ℕ → Y → Y} (mθ : ∀ j, Measurable (θ j)) (i : ℕ) :
    Measurable (printedUnaryFamily θ i) :=
  measurable_evalCode mY mθ (codeAt i)

/-- Prefix the actual list of instructions. The resulting function agrees
with the composite on every input. -/
theorem printedUnaryFamily_precompose (θ : ℕ → Y → Y) (i j : ℕ) :
    ∃ k, printedUnaryFamily θ k = printedUnaryFamily θ i ∘ θ j := by
  obtain ⟨k, hk⟩ := codeAt_surjective { codeAt i with word := j :: (codeAt i).word }
  refine ⟨k, ?_⟩
  rw [printedUnaryFamily, hk]
  rfl

theorem printedUnaryFamily_invariant {F : Y → Y → Prop} (hF : Equivalence F)
    {θ : ℕ → Y → Y} (hθ : PrescribedClassReadouts F θ) (y z : Y) (hyz : F y z) :
    Set.range (fun i => printedUnaryFamily θ i y) =
      Set.range (fun i => printedUnaryFamily θ i z) := by
  have transfer (u v : Y) (hvu : F v u) :
      Set.range (fun i => printedUnaryFamily θ i u) ⊆
        Set.range (fun i => printedUnaryFamily θ i v) := by
    obtain ⟨j, hj⟩ := (hθ.enumerates v u).mp hvu
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := printedUnaryFamily_precompose θ i j
    exact ⟨k, (congrFun hk v).trans (congrArg (printedUnaryFamily θ i) hj)⟩
  exact Set.Subset.antisymm (transfer y z (hF.symm hyz)) (transfer z y hyz)

/-- The first and second physical roots give one of the unary outputs as
soon as their underlying records are related. No successful decoding
assumption is needed for this identity. -/
theorem paired_evaluation {F : Y → Y → Prop} {θ : ℕ → Y → Y}
    (hθ : PrescribedClassReadouts F θ) {n : ℕ} (T : PrefixTable n)
    (r : Cantor → Y) (tag : Cantor → ℕ) (w v : Cantor) (h : F (r w) (r v)) :
    ∃ i, printedUnaryFamily θ i (r w) =
      tableEvaluator (extendReadouts θ) T
        (taggedRoot (fun u => (r u).val) tag w)
        (taggedRoot (fun u => (r u).val) tag v) := by
  obtain ⟨j, hj⟩ := (hθ.enumerates _ _).mp h
  obtain ⟨i, hi⟩ := printedUnaryFamily_covers θ T (rootLead w, tag w) (rootLead v, tag v) j []
  refine ⟨i, ?_⟩
  simpa only [readWord, hj, taggedRoot] using hi (r w)

theorem measurable_interleave (b : Cantor) : Measurable (physicalInterleaveTape b) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i % 2 = 0
  · simp only [physicalInterleaveTape, ite_eq_left hi]
    exact measurable_const
  · simp only [physicalInterleaveTape, ite_eq_right hi]
    exact measurable_pi_apply (i / 2)

theorem countable_records {G : Set Cantor} {r : Cantor → Y}
    (hr : ∀ u, {w | w ∈ G ∧ r w = u}.Countable) (p : Cantor) :
    {w | w ∈ G ∧ (r w).val = p}.Countable := by
  by_cases hp : p ∈ Y
  · apply Set.Countable.mono _ (hr ⟨p, hp⟩)
    intro w hw
    exact ⟨hw.1, Subtype.ext hw.2⟩
  · apply Set.countable_empty.mono
    intro w hw
    exact (hp (hw.2 ▸ (r w).property)).elim

theorem physical_child_readout {F : Y → Y → Prop} {θ : ℕ → Y → Y}
    (hθ : PrescribedClassReadouts F θ) {f : Cantor → Y}
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (b : Cantor) (s : Fin 64) (w : Cantor) :
    ∃ j, extendReadouts θ j (f (physicalInterleaveTape b w)).val =
      (f (physicalInterleaveTape b
        (physicalFreeGroupChild physicalArithmeticAddress (physicalLetterDigits.symm s) w))).val := by
  obtain ⟨h₁, h₂⟩ := physicalArithmeticShift_join_sameTuring b w (physicalLetterDigits.symm s)
  obtain ⟨j, hj⟩ := (hθ.enumerates _ _).mp (hom _ _ ⟨h₂, h₁⟩)
  exact ⟨j, (extendReadouts_val θ j _).trans (congrArg Subtype.val hj)⟩

theorem physical_mask_related {F : Y → Y → Prop} {f : Cantor → Y}
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) (b w : Cantor) :
    F (f (physicalInterleaveTape b w))
      (f (physicalInterleaveTape b
        (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) w))) := by
  obtain ⟨h₁, h₂⟩ := physicalArithmeticMask_join_sameTuring b w
  exact hom _ _ ⟨h₂, h₁⟩

/-- This is a fixed event for the whole bank. It has no table, tag, mask
or error budget as a parameter. -/
def recoveryEvent (θ : ℕ → Y → Y) (f : Cantor → Y) (b : Cantor) : Set Cantor :=
  {w | ∃ j, printedUnaryFamily θ j (f (physicalInterleaveTape b w)) = b}

theorem measurableSet_recoveryEvent (mY : MeasurableSet Y)
    {θ : ℕ → Y → Y} (mθ : ∀ j, Measurable (θ j)) {f : Cantor → Y}
    (mf : Measurable f) (b : Cantor) : MeasurableSet (recoveryEvent θ f b) := by
  have he : recoveryEvent θ f b =
      ⋃ j, (printedUnaryFamily θ j ∘ f ∘ physicalInterleaveTape b) ⁻¹' {b} := by
    ext w
    simp only [recoveryEvent, mem_ofPred_eq, mem_iUnion, mem_preimage,
      Function.comp_apply, mem_singleton_iff]
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    ((measurable_printedUnaryFamily mY mθ j).comp (mf.comp (measurable_interleave b)))
      (measurableSet_singleton b)

section

variable (mY : MeasurableSet Y)
include mY

/-- The sole application of the finite readout. Both estimates concern
the very same Borel event, for every choice of error budget. -/
theorem recovery_bounds (hReadout : PrintedFiniteReadout)
    {F : Y → Y → Prop} {θ : ℕ → Y → Y} (hθ : PrescribedClassReadouts F θ)
    (f : Cantor → Y) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (b : Cantor) (G : Set Cantor) (mG : MeasurableSet G)
    (hG : fairHaar Gᶜ = 0)
    (hfib : ∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
      fairHaar (recoveryEvent θ f b)ᶜ ≤ 4 * ENNReal.ofReal δ ∧
      1 - 4 * ENNReal.ofReal δ ≤ fairHaar (recoveryEvent θ f b) := by
  let r := fun w => f (physicalInterleaveTape b w)
  let R := fun w => (r w).val
  have mR : Measurable R :=
    measurable_subtype_coe.comp (mf.comp (measurable_interleave b))
  obtain ⟨tag, _, _, htable⟩ := hReadout (extendReadouts θ)
    (measurable_extendReadouts mY hθ.measurable) R mR G mG hG
    (countable_records (r := r) hfib)
    (fun s => Filter.Eventually.of_forall (physical_child_readout hθ hom b s))
  intro δ hδ hδ'
  obtain ⟨n, T, hT⟩ := htable δ hδ hδ'
  obtain ⟨E, _, hmass, hbits⟩ := hT (physicalRosterInitialMask b)
  have hsub : (recoveryEvent θ f b)ᶜ ⊆ E := by
    intro w hw
    by_contra hwE
    let v := physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) w
    obtain ⟨i, hi⟩ := paired_evaluation hθ T r tag w v (physical_mask_related hom b w)
    apply hw
    refine ⟨i, hi.trans ?_⟩
    funext k
    exact (hbits w hwE k).trans (physicalRosterInitialMask_bits b k)
  have hfail := (measure_mono hsub).trans hmass
  refine ⟨hfail, tsub_le_iff_right.mpr ?_⟩
  have hm := measurableSet_recoveryEvent mY hθ.measurable mf b
  calc
    (1 : ℝ≥0∞) = fairHaar (recoveryEvent θ f b) + fairHaar (recoveryEvent θ f b)ᶜ :=
      ((measure_add_measure_compl hm).trans measure_univ).symm
    _ ≤ _ := add_le_add le_rfl hfail

/-- §10.7.2 for any prescribed class enumeration, with no new choice of bank. -/
theorem printed_payload_prescribed_of_readout
    (hReadout : PrintedFiniteReadout)
    (F : Y → Y → Prop) (hF : Equivalence F)
    (θ : ℕ → Y → Y) (hθ : PrescribedClassReadouts F θ) :
      let ψ := printedUnaryFamily θ
      (∀ j, Measurable (ψ j)) ∧
      (∀ y z, F y z → Set.range (fun j => ψ j y) = Set.range (fun j => ψ j z)) ∧
      ∀ (f : Cantor → Y) (_mf : Measurable f)
        (_hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
        (b : Cantor) (G : Set Cantor) (_mG : MeasurableSet G)
        (_hG : fairHaar Gᶜ = 0)
        (_hfib : ∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable),
        ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b := by
  refine ⟨measurable_printedUnaryFamily mY hθ.measurable,
    printedUnaryFamily_invariant hF hθ, ?_⟩
  intro f mf hom b G mG hG hfib
  apply ae_of_arbitrary_small_decoder_failure fairHaar _ (ε₀ := 1 / 32) (by norm_num)
  intro δ hδ hδ'
  exact (recovery_bounds mY hReadout hθ f mf hom b G mG hG hfib δ hδ hδ').1

-- Retain the printed names of all hypotheses in the quantified conclusion.
set_option linter.unusedVariables false in
/-- The printed §10.7.2, conditional on the single-record total Borel readout. -/
theorem printed_payload_10_7_2_of_readout
    (hReadout : PrintedFiniteReadout)
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable) :
    ∃ θ : ℕ → Y → Y, PrescribedClassReadouts F θ ∧
      let ψ := printedUnaryFamily θ
      (∀ j, Measurable (ψ j)) ∧
      (∀ y z, F y z → Set.range (fun j => ψ j y) = Set.range (fun j => ψ j z)) ∧
      ∀ (f : Cantor → Y) (mf : Measurable f)
        (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
        (b : Cantor) (G : Set Cantor) (mG : MeasurableSet G)
        (hG : fairHaar Gᶜ = 0)
        (hfib : ∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable),
        ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b := by
  obtain ⟨θ, hθ⟩ := exists_prescribedClassReadouts mY F hF mF cF
  exact ⟨θ, hθ, printed_payload_prescribed_of_readout mY hReadout F hF θ hθ⟩

end

/-- Independent statement for use by §10.7.3. It contains no readout premise. -/
def Payload1072 : Prop :=
  ∀ {Y : Set Cantor}, MeasurableSet Y →
  ∀ (F : Y → Y → Prop), Equivalence F →
    MeasurableSet {p : Y × Y | F p.1 p.2} →
    (∀ y, {z | F y z}.Countable) →
    ∃ θ : ℕ → Y → Y, PrescribedClassReadouts F θ ∧
      let ψ := printedUnaryFamily θ
      (∀ j, Measurable (ψ j)) ∧
      (∀ y z, F y z → Set.range (fun j => ψ j y) = Set.range (fun j => ψ j z)) ∧
      ∀ (f : Cantor → Y) (_mf : Measurable f)
        (_hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
        (b : Cantor) (G : Set Cantor) (_mG : MeasurableSet G)
        (_hG : fairHaar Gᶜ = 0)
        (_hfib : ∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable),
        ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b

theorem payload1072_of_readout (hReadout : PrintedFiniteReadout) : Payload1072 := by
  intro Y mY
  exact printed_payload_10_7_2_of_readout mY hReadout

end IU1072Payload

end
