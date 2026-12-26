import IU13BBase
import IUActualGround
import Mathlib.SetTheory.ZFC.Ordinal

/-!
First forcing of §13.B.1 restricted to the mandatory values at eventually
constant sequences. Extension points from the stronger to the weaker assignment.
-/

set_option autoImplicit false

namespace IU13B.First

theorem ext_id (a : Assignment) : a.Ext a := fun _ _ h => h

theorem ext_comp {a b c : Assignment} (ab : a.Ext b) (bc : b.Ext c) :
    a.Ext c := fun x y h => ab x y (bc x y h)

theorem chain_ext (u : ℕ → Assignment) (step : ∀ n, (u (n + 1)).Ext (u n))
    {m n : ℕ} (h : m ≤ n) : (u n).Ext (u m) := by
  induction n, h using Nat.le_induction with
  | base => exact ext_id _
  | succ n _ ih => exact ext_comp (step n) ih

/-- The common strengthening is exactly the union of the graphs. -/
theorem countably_closed (u : ℕ → Assignment) (step : ∀ n, (u (n + 1)).Ext (u n)) :
    ∃ a : Assignment, (∀ n, a.Ext (u n)) ∧
      ∀ x y, a.val x = some y ↔ ∃ n, (u n).val x = some y := by
  classical
  let f (x : C) := if h : ∃ n, (u n).val x ≠ none then (u h.choose).val x else none
  have read (x y : C) : f x = some y ↔ ∃ n, (u n).val x = some y := by
    dsimp only [f]
    split
    · rename_i h
      refine ⟨fun e => ⟨h.choose, e⟩, ?_⟩
      rintro ⟨n, hn⟩
      rcases le_total n h.choose with hl | hl
      · exact chain_ext u step hl x y hn
      · cases hx : (u h.choose).val x with
        | none => exact (h.choose_spec hx).elim
        | some z => exact (chain_ext u step hl x z hx).symm.trans hn
    · rename_i h
      refine ⟨(fun e => nomatch e), ?_⟩
      rintro ⟨n, hn⟩
      exact (h ⟨n, by rw [hn]; simp⟩).elim
  have small : {x | f x ≠ none}.Countable := by
    refine (Set.countable_iUnion fun n => (u n).small).mono ?_
    intro x hx
    change f x ≠ none at hx
    cases e : f x with
    | none => exact (hx e).elim
    | some y =>
      obtain ⟨n, hn⟩ := (read x y).mp e
      exact Set.mem_iUnion.mpr ⟨n, by change (u n).val x ≠ none; rw [hn]; simp⟩
  exact ⟨⟨f, small, fun x hx => (read x _).mpr ⟨0, (u 0).fixed x hx⟩⟩,
    fun n x y h => (read x y).mpr ⟨n, h⟩, read⟩

def Dense (D : Set Assignment) : Prop := ∀ p : Assignment, ∃ q ∈ D, q.Ext p

/-- A strengthening lies below a member of each dense set. -/
theorem meet_countable (D : ℕ → Set Assignment) (hd : ∀ n, Dense (D n))
    (p : Assignment) :
    ∃ q : Assignment, q.Ext p ∧ ∀ n, ∃ t ∈ D n, q.Ext t := by
  let pick (n : ℕ) (a : Assignment) := (hd n a).choose
  let u (n : ℕ) : Assignment := Nat.rec p (fun k a => pick k a) n
  have spec (n : ℕ) : u (n+1) ∈ D n ∧ (u (n + 1)).Ext (u n) :=
    (hd n (u n)).choose_spec
  obtain ⟨q, hq, _⟩ := countably_closed u (fun n => (spec n).2)
  exact ⟨q, hq 0, fun n => ⟨_, (spec n).1, hq (n+1)⟩⟩

/-- Each set lists positive witnesses for a digit. There is no antichain
or downward closure requirement on the list. -/
abbrev Name := ℕ → Set Assignment

def Positive (T : Set Assignment) (a : Assignment) : Prop := ∃ t ∈ T, a.Ext t

def Negative (T : Set Assignment) (a : Assignment) : Prop :=
  ∀ b : Assignment, b.Ext a → ¬ Positive T b

def Deciding (T : Set Assignment) : Set Assignment :=
  {a | Positive T a ∨ Negative T a}

theorem dense_deciding (T : Set Assignment) : Dense (Deciding T) := by
  intro a
  by_cases h : ∃ b : Assignment, b.Ext a ∧ Positive T b
  · obtain ⟨b, hba, hp⟩ := h
    exact ⟨b, Or.inl hp, hba⟩
  · exact ⟨a, Or.inr (fun b e k => h ⟨b, e, k⟩), ext_id a⟩

theorem deciding_down {T : Set Assignment} {b a : Assignment} (e : b.Ext a)
    (h : a ∈ Deciding T) : b ∈ Deciding T := by
  rcases h with ⟨t, ht, hat⟩ | hn
  · exact Or.inl ⟨t, ht, ext_comp e hat⟩
  · exact Or.inr (fun c hc => hn c (ext_comp hc e))

def AllDecided (A : Name) : Set Assignment := {q | ∀ n, q ∈ Deciding (A n)}

theorem dense_allDecided (A : Name) : Dense (AllDecided A) := by
  intro a
  obtain ⟨b, h, hh⟩ := meet_countable (fun n => Deciding (A n))
    (fun n => dense_deciding (A n)) a
  refine ⟨b, ?_, h⟩
  intro n
  obtain ⟨t, ht, e⟩ := hh n
  exact deciding_down e ht

structure IsFilter (G : Set Assignment) : Prop where
  nonempty : G.Nonempty
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r.Ext p ∧ r.Ext q
  upward : ∀ ⦃p q : Assignment⦄, p ∈ G → p.Ext q → q ∈ G

open Classical in
noncomputable def read (A : Name) (G : Set Assignment) : C :=
  fun n => decide (∃ t ∈ G, t ∈ A n)

open Classical in
noncomputable def valueAt (A : Name) (a : Assignment) : C :=
  fun n => decide (Positive (A n) a)

/-- Every filter through a deciding condition reads the same entire real. -/
theorem read_eq_valueAt (A : Name) {a : Assignment} (ha : a ∈ AllDecided A)
    {G : Set Assignment} (hg : IsFilter G) (haG : a ∈ G) :
    read A G = valueAt A a := by
  classical
  funext n
  apply Bool.eq_iff_iff.mpr
  simp only [read, valueAt, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, htA⟩
    rcases ha n with hp | hn
    · exact hp
    obtain ⟨r, _, hra, hrt⟩ := hg.directed haG ht
    exact (hn r hra ⟨t, htA, hrt⟩).elim
  · rintro ⟨t, htA, hat⟩
    exact ⟨t, hg.upward haG hat, htA⟩

/-- Ground-universe form of simultaneous decision for arbitrary bit names. -/
theorem no_new_real_dense (A : Name) (p : Assignment) :
    ∃ q : Assignment, q.Ext p ∧ ∃ z : C,
      ∀ G : Set Assignment, IsFilter G → q ∈ G → read A G = z := by
  obtain ⟨q, hq, e⟩ := dense_allDecided A p
  exact ⟨q, e, valueAt A q, fun _ hg h => read_eq_valueAt A hq hg h⟩

end IU13B.First

/-! ## The assignment order as an internal poset

Use the von Neumann naturals, subsets of ω for reals and Kuratowski
graphs for assignments. Countability has to be witnessed *in* the ground.
All graphs of conditions here are nonempty because of the endpoint codes.
-/
noncomputable section
namespace IU13B.First.Ground

open ZFSet IUActualGroundForcing

abbrev Z := ZFSet.{0}

def digit (n : ℕ) : Z := (n : Ordinal.{0}).toZFSet
def omegaSet : Z := range digit
def tape (x : C) : Z := range fun n : {n : ℕ // x n = true} => digit n.val

def graph (a : Assignment) : Z :=
  range fun xy : {p : C × C // a.val p.1 = some p.2} => pair (tape xy.val.1) (tape xy.val.2)

def seqCode (u : ℕ → Z) : Z := range fun n => pair (digit n) (u n)

def Enumerated (M S : Z) : Prop := ∃ u : ℕ → Z, seqCode u ∈ M ∧ range u = S

theorem digit_inj : Function.Injective digit := by
  intro m n h
  simpa [digit] using congrArg ZFSet.rank h

theorem mem_omegaSet (n : ℕ) : digit n ∈ omegaSet := mem_range.mpr ⟨n, rfl⟩

theorem mem_tape (n : ℕ) (x : C) : digit n ∈ tape x ↔ x n = true := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := mem_range.mp h
    rw [← digit_inj hm]
    exact m.property
  · intro h
    exact mem_range.mpr ⟨⟨n, h⟩, rfl⟩

theorem tape_inj : Function.Injective tape := by
  intro x y h
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [← mem_tape, ← mem_tape, h]

theorem mem_graph {x y : C} {a : Assignment} :
    pair (tape x) (tape y) ∈ graph a ↔ a.val x = some y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := mem_range.mp h
    obtain ⟨hx, hy⟩ := pair_inj.mp hp
    rw [← tape_inj hx, ← tape_inj hy]
    exact p.property
  · exact fun h => mem_range.mpr ⟨⟨(x, y), h⟩, rfl⟩

theorem graph_ext {a b : Assignment} : graph a ⊆ graph b ↔ b.Ext a := by
  constructor
  · exact fun h x y hxy => mem_graph.mp (h (mem_graph.mpr hxy))
  · intro h z hz
    obtain ⟨p, rfl⟩ := mem_range.mp hz
    exact mem_graph.mpr (h _ _ p.property)

theorem seqCode_iff (u : ℕ → Z) (n : ℕ) (z : Z) :
    pair (digit n) z ∈ seqCode u ↔ z = u n := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := mem_range.mp h
    obtain ⟨e, hv⟩ := pair_inj.mp hm
    rw [← digit_inj e]
    exact hv.symm
  · rintro rfl
    exact mem_range.mpr ⟨n, rfl⟩

variable {M : Z} (P : InternalForcing M)

/-- Exact coding, with no ambient countability substituted for internal
countability. The poset is supplied as a pair of sets in the ground. -/
structure Assigned : Prop where
  carrier : ∀ z : Z, z ∈ P.carrier ↔ z ∈ M ∧ Enumerated M z ∧ ∃ a, graph a = z
  order : ∀ p q : P.Conditions, P.le p q ↔ q.val ⊆ p.val

/-- The flattening identity uses only ordinary pairing of naturals. -/
theorem flatten_range (g : ℕ → ℕ → Z) :
    range (fun k : ℕ => g k.unpair.1 k.unpair.2) = sUnion (range fun n => range (g n)) := by
  refine ZFSet.ext fun x => ?_
  rw [mem_range, mem_sUnion]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, mem_range.mpr ⟨k.unpair.1, rfl⟩, mem_range.mpr ⟨k.unpair.2, rfl⟩⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨n, rfl⟩ := mem_range.mp hs
    obtain ⟨m, rfl⟩ := mem_range.mp hx
    exact ⟨Nat.pair n m, by rw [Nat.unpair_pair]⟩

/-- Arithmetic closure, choice for sets of enumerations and dependent
choice on internal serial relations. All sequences produced have actual
graphs in M. None of the clauses refer to a forcing order, names or filters. -/
structure SequenceFragment (M : Z) : Prop where
  omega_mem : omegaSet ∈ M
  flatten : ∀ g : ℕ → ℕ → Z, seqCode (fun n => seqCode (g n)) ∈ M →
    seqCode (fun k : ℕ => g k.unpair.1 k.unpair.2) ∈ M
  chooseEnums : ∀ f : ℕ → Z, seqCode f ∈ M → (∀ n, Enumerated M (f n)) →
    ∃ g : ℕ → ℕ → Z, seqCode (fun n => seqCode (g n)) ∈ M ∧ ∀ n, range (g n) = f n
  dc : ∀ X ∈ M, ∀ R ∈ M, ∀ p ∈ X,
    (∀ i ∈ omegaSet, ∀ x ∈ X, ∃ y ∈ X, pair i (pair x y) ∈ R) →
    ∃ u : ℕ → Z, seqCode u ∈ M ∧ u 0 = p ∧ (∀ n, u n ∈ X) ∧
      ∀ n, pair (digit n) (pair (u n) (u (n+1))) ∈ R

theorem enumerated_union (S : SequenceFragment M) {f : ℕ → Z}
    (hf : seqCode f ∈ M) (he : ∀ n, Enumerated M (f n)) :
    Enumerated M (sUnion (range f)) := by
  obtain ⟨g, hg, hg'⟩ := S.chooseEnums f hf he
  refine ⟨_, S.flatten g hg, ?_⟩
  rw [flatten_range, funext hg']

include P in
theorem value_mem {f : ℕ → Z} (hf : seqCode f ∈ M) (n : ℕ) : f n ∈ M := by
  have hp := P.down hf ((seqCode_iff f n _).mpr rfl)
  exact P.down (P.down hp (mem_insert_of_mem _ (mem_singleton.mpr rfl))) (mem_insert_of_mem _ (mem_singleton.mpr rfl))

include P in
theorem range_mem (B : CheckFragment M) (S : SequenceFragment M) {f : ℕ → Z}
    (hf : seqCode f ∈ M) : range f ∈ M := by
  have funGraph : ∀ x ∈ omegaSet, ∃ y ∈ M, pair x y ∈ seqCode f ∧
      ∀ z ∈ M, pair x z ∈ seqCode f → z = y := by
    intro x hx
    obtain ⟨n, rfl⟩ := mem_range.mp hx
    exact ⟨_, value_mem P hf n, (seqCode_iff f n _).mpr rfl,
      fun z _ => (seqCode_iff f n z).mp⟩
  obtain ⟨W, hW, spec⟩ := B.values _ hf _ S.omega_mem funGraph
  suffices W = range f by rwa [← this]
  refine ZFSet.ext fun x => ?_
  constructor
  · intro hx
    obtain ⟨k, hk, he⟩ := (spec x (P.down hW hx)).mp hx
    obtain ⟨n, rfl⟩ := mem_range.mp hk
    exact mem_range.mpr ⟨n, ((seqCode_iff f n x).mp he).symm⟩
  · intro hx
    obtain ⟨n, rfl⟩ := mem_range.mp hx
    exact (spec _ (value_mem P hf n)).mpr ⟨_, mem_omegaSet n, (seqCode_iff f n _).mpr rfl⟩

/-- Closure for descending *ground-coded* sequences of conditions, using
the actual union as the common stronger condition. -/
theorem closed_in_ground (A : Assigned P) (B : CheckFragment M) (S : SequenceFragment M)
    (u : ℕ → P.Conditions) (hu : seqCode (fun n => (u n).val) ∈ M)
    (step : ∀ n, P.le (u (n+1)) (u n)) :
    ∃ q : P.Conditions, q.val = sUnion (range fun n => (u n).val) ∧ ∀ n, P.le q (u n) := by
  have spec (n : ℕ) := (A.carrier _).mp (u n).property
  choose a ha using fun n => (spec n).2.2
  have hstep (n : ℕ) : (a (n+1)).Ext (a n) := by
    rw [← graph_ext, ha, ha]
    exact (A.order _ _).mp (step n)
  obtain ⟨b, hb, hval⟩ := countably_closed a hstep
  have eq : graph b = sUnion (range fun n => (u n).val) := by
    refine ZFSet.ext fun z => ?_
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := mem_range.mp hz
      obtain ⟨n, hn⟩ := (hval _ _).mp w.property
      exact mem_sUnion.mpr ⟨graph (a n), mem_range.mpr ⟨n, (ha n).symm⟩, mem_graph.mpr hn⟩
    · intro hz
      obtain ⟨s, hs, hx⟩ := mem_sUnion.mp hz
      obtain ⟨n, rfl⟩ := mem_range.mp hs
      rw [← ha n] at hx
      exact (graph_ext.mpr (hb n)) hx
  have mem := (A.carrier _).mpr ⟨B.sUnion (range_mem P B S hu),
    enumerated_union S hu (fun n => (spec n).2.1), b, eq⟩
  refine ⟨⟨_, mem⟩, rfl, fun n => (A.order _ _).mpr ?_⟩
  exact fun _ hx => mem_sUnion.mpr ⟨_, mem_range.mpr ⟨n, rfl⟩, hx⟩

/-! ## Three more instances of Separation

All formulas are closed pure-membership sentences under the same syntactic
conventions as the public atomic forcing theorem. In particular the digit
test refers to a set of pairs F, and never quantifies over external names.
-/
namespace Syntax

open IUActualGroundForcing.Membership

def positive (c o f t i p : Tm) : Fm :=
  IUActualGroundForcing.Membership.E fun w =>
    both (member (pack i w) f) (forcesMem c o p w t)

def settles (c o f t i p : Tm) : Fm :=
  either (positive c o f t i p) (Ab c fun q =>
    implies (member (pack q p) o) (negation (positive c o f t i q)))

inductive Clause where
  | step | dense | bits

def Clause.code : Clause → Formula
  | .step => (A fun c => A fun o => A fun f => A fun t => A fun u => A fun s =>
      separate s fun z => Eb u fun i => Eb c fun x => Eb c fun y =>
        both (equal z (pack i (pack x y)))
          (both (member (pack y x) o) (settles c o f t i y))) 0
  | .dense => (A fun c => A fun o => A fun f => A fun t => A fun u =>
      separate c fun p => Ab u fun i => settles c o f t i p) 0
  | .bits => (A fun c => A fun o => A fun f => A fun t => A fun u => A fun p =>
      separate u fun i => positive c o f t i p) 0

theorem Clause.closed (c : Clause) : c.code.Scoped 0 := by
  cases c <;> decide

end Syntax

def ModelsSeparation (M : Z) : Prop :=
  ∀ c : Syntax.Clause, c.code.Realize M []

def Test (M X O F t i p : Z) : Prop :=
  ∃ w ∈ M, pair i w ∈ F ∧ DecisionFormula.Member M X O p w t

def Settles (M X O F t i p : Z) : Prop :=
  Test M X O F t i p ∨ ∀ q ∈ X, pair q p ∈ O → ¬ Test M X O F t i q

def Stage (M X O F t u z : Z) : Prop :=
  ∃ i ∈ u, ∃ x ∈ X, ∃ y ∈ X, z = pair i (pair x y) ∧ pair y x ∈ O ∧ Settles M X O F t i y

structure SepFragment (M : Z) : Prop where
  step : ∀ X ∈ M, ∀ O ∈ M, ∀ F ∈ M, ∀ t ∈ M, ∀ u ∈ M, ∀ s ∈ M,
    DecisionFormula.Separate M s (Stage M X O F t u)
  dense : ∀ X ∈ M, ∀ O ∈ M, ∀ F ∈ M, ∀ t ∈ M, ∀ u ∈ M,
    DecisionFormula.Separate M X (fun p => ∀ i ∈ u, Settles M X O F t i p)
  bits : ∀ X ∈ M, ∀ O ∈ M, ∀ F ∈ M, ∀ t ∈ M, ∀ u ∈ M, ∀ p ∈ M,
    DecisionFormula.Separate M u (fun i => Test M X O F t i p)

include P in
theorem separation (B : ModelsGround M) (H : ModelsSeparation M) : SepFragment M := by
  have eval (c : Syntax.Clause) : c.code.eval M [] :=
    (IUActualGroundForcing.Membership.realize_iff P (B.base P) c.code c.closed).mp (H c)
  exact ⟨eval .step, eval .dense, eval .bits⟩

theorem test_down {F t i : Z} {p q : P.Conditions} (e : P.le q p)
    (h : Test M P.carrier P.orderCode F t i p.val) :
    Test M P.carrier P.orderCode F t i q.val := by
  obtain ⟨w, hw, hg, hm⟩ := h
  exact ⟨w, hw, hg, fun s hs le => hm s hs (P.trans (p := ⟨s, hs⟩) le e)⟩

theorem settles_down {F t i : Z} {p q : P.Conditions} (e : P.le q p)
    (h : Settles M P.carrier P.orderCode F t i p.val) :
    Settles M P.carrier P.orderCode F t i q.val := by
  rcases h with h | h
  · exact Or.inl (test_down P e h)
  · exact Or.inr (fun s hs le => h s hs (P.trans (p := ⟨s, hs⟩) le e))

theorem settle_one (F t i : Z) (p : P.Conditions) :
    ∃ q : P.Conditions, P.le q p ∧ Settles M P.carrier P.orderCode F t i q.val := by
  by_cases h : ∃ q : P.Conditions, P.le q p ∧ Test M P.carrier P.orderCode F t i q.val
  · obtain ⟨q, he, hq⟩ := h
    exact ⟨q, he, Or.inl hq⟩
  · exact ⟨p, P.refl p, Or.inr fun s hs le hq => h ⟨⟨s, hs⟩, le, hq⟩⟩

theorem settle_all (A : Assigned P) (B : CheckFragment M) (S : SequenceFragment M)
    (H : SepFragment M) {F t : Z} (hF : F ∈ M) (ht : t ∈ M) (p : P.Conditions) :
    ∃ q : P.Conditions, P.le q p ∧ ∀ i ∈ omegaSet, Settles M P.carrier P.orderCode F t i q.val := by
  have hdom := B.prod S.omega_mem (B.prod P.carrier_mem P.carrier_mem)
  obtain ⟨R, hR, hs⟩ := H.step _ P.carrier_mem _ P.order_mem _ hF _ ht _ S.omega_mem _ hdom
  have serial : ∀ i ∈ omegaSet, ∀ x ∈ P.carrier, ∃ y ∈ P.carrier, pair i (pair x y) ∈ R := by
    intro i hi x hx
    obtain ⟨y, he, hy⟩ := settle_one P F t i ⟨x, hx⟩
    have helem := pair_mem_prod.mpr ⟨hi, pair_mem_prod.mpr ⟨hx, y.property⟩⟩
    exact ⟨_, y.property, (hs _ (P.down hdom helem)).mpr
      ⟨helem, i, hi, x, hx, y.val, y.property, rfl, he, hy⟩⟩
  obtain ⟨v, hv, hv0, hv', hstep⟩ := S.dc _ P.carrier_mem _ hR _ p.property serial
  let u (n : ℕ) : P.Conditions := ⟨v n, hv' n⟩
  have step (n : ℕ) : P.le (u (n+1)) (u n) ∧
      Settles M P.carrier P.orderCode F t (digit n) (u (n+1)).val := by
    obtain ⟨i, _, x, _, y, _, hi, hle, hd⟩ := ((hs _ (P.down hR (hstep n))).mp (hstep n)).2
    obtain ⟨rfl, hxy⟩ := pair_inj.mp hi
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hxy
    exact ⟨hle, hd⟩
  obtain ⟨q, _, hq⟩ := closed_in_ground P A B S u hv (fun n => (step n).1)
  have h0 : u 0 = p := Subtype.ext hv0
  refine ⟨q, h0 ▸ hq 0, ?_⟩
  intro i hi
  obtain ⟨n, rfl⟩ := mem_range.mp hi
  exact settles_down P (hq (n+1)) (step n).2

theorem meet_decision (A : Assigned P) (B : CheckFragment M) (S : SequenceFragment M)
    (H : SepFragment M) {F t : Z} (hF : F ∈ M) (ht : t ∈ M)
    {G : Set P.Conditions} (hg : Generic P G) :
    ∃ p ∈ G, ∀ i ∈ omegaSet, Settles M P.carrier P.orderCode F t i p.val := by
  obtain ⟨D, hD, hd⟩ := H.dense _ P.carrier_mem _ P.order_mem _ hF _ ht _ S.omega_mem
  have sub : D ⊆ P.carrier := fun z hz => ((hd z (P.down hD hz)).mp hz).1
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D := by
    obtain ⟨q, he, hq⟩ := settle_all P A B S H hF ht p
    exact ⟨_, he, (hd _ (P.down P.carrier_mem q.property)).mpr ⟨q.property, hq⟩⟩
  obtain ⟨p, hp, hd'⟩ := hg.meets hD sub dense
  exact ⟨p, hp, ((hd _ (P.down hD hd')).mp hd').2⟩

theorem test_iff (B : ModelsGround M) {F t i : Z}
    (hc : CheckFormula.Covers M P.carrier omegaSet F)
    (ht : t ∈ M) (hi : i ∈ omegaSet) (p : P.Conditions) :
    Test M P.carrier P.orderCode F t i p.val ↔ AtomicForcesMem P p (checkName P i) t := by
  have base := (B.checkFragment P).toGroundBase
  have corr := CheckFormula.correct P base hc.1
  have hiF := (CheckFormula.entry P corr (CheckFormula.canonical P base hc)).2.2 i hi
  have hiM := (CheckFormula.entry P corr hiF).2.1
  constructor
  · rintro ⟨w, _, hw, h⟩
    have ew := CheckFormula.value_eq P base hc.1 hw
    subst w
    exact (DecisionFormula.member_iff P (B.eqFragment P) p hiM ht).mp h
  · exact fun h => ⟨_, hiM, hiF, (DecisionFormula.member_iff P (B.eqFragment P) p hiM ht).mpr h⟩

theorem test_truth (B : ModelsGround M) {F t i : Z}
    (hc : CheckFormula.Covers M P.carrier omegaSet F)
    (ht : t ∈ M) (hi : i ∈ omegaSet) {G : Set P.Conditions} (hg : Generic P G)
    {p : P.Conditions} (hp : p ∈ G) (hd : Settles M P.carrier P.orderCode F t i p.val) :
    Test M P.carrier P.orderCode F t i p.val ↔ i ∈ val P G t := by
  have base := (B.checkFragment P).toGroundBase
  have corr := CheckFormula.correct P base hc.1
  have hiF := (CheckFormula.entry P corr (CheckFormula.canonical P base hc)).2.2 i hi
  have hiM := (CheckFormula.entry P corr hiF).2.1
  have truth := ground_atomic_mem P B hg hiM ht
  rw [val_checkName P G hg.nonempty] at truth
  rw [truth]
  constructor
  · exact fun h => ⟨p, hp, (test_iff P B hc ht hi p).mp h⟩
  · rintro ⟨q, hq, h⟩
    rcases hd with hpos | hneg
    · exact hpos
    obtain ⟨r, _, erp, erq⟩ := hg.directed hp hq
    exact (hneg _ r.property erp (test_down P erq ((test_iff P B hc ht hi q).mpr h))).elim

/-- A single ground set reads the entire real, for an arbitrary ground
name whose interpretation in this filter is contained in ω. -/
theorem old_value (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (H : ModelsSeparation M) {G : Set P.Conditions} (hg : Generic P G)
    {t : Z} (ht : t ∈ M) (hreal : val P G t ⊆ omegaSet) : val P G t ∈ M := by
  obtain ⟨F, hF, hc⟩ := checkGraph P (B.checkFragment P) S.omega_mem
  have sep := separation P B H
  obtain ⟨p, hp, hd⟩ := meet_decision P A (B.checkFragment P) S sep hF ht hg
  obtain ⟨r, hr, hr'⟩ := sep.bits _ P.carrier_mem _ P.order_mem _ hF _ ht _ S.omega_mem
    _ (P.down P.carrier_mem p.property)
  suffices val P G t = r by rwa [this]
  refine ZFSet.ext fun i => ?_
  constructor
  · intro h
    have hi := hreal h
    exact (hr' _ (P.down S.omega_mem hi)).mpr
      ⟨hi, (test_truth P B hc ht hi hg hp (hd _ hi)).mpr h⟩
  · intro h
    obtain ⟨hi, test⟩ := (hr' _ (P.down hr h)).mp h
    exact (test_truth P B hc ht hi hg hp (hd _ hi)).mp test

/-- The actual extension and the actual transitive ground have the same
subsets of ω. The extension is the public hereditary-name valuation. -/
theorem no_new_real (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (H : ModelsSeparation M) {G : Set P.Conditions} (hg : Generic P G)
    {x : Z} (hx : x ⊆ omegaSet) : x ∈ extension P G ↔ x ∈ M := by
  refine ⟨?_, fun h => ground_subset_extension P (B.checkFragment P) hg h⟩
  intro h
  obtain ⟨t, ht, _, rfl⟩ := (mem_extension P G x).mp h
  exact old_value P A B S H hg ht hx

theorem no_new_tape (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (H : ModelsSeparation M) {G : Set P.Conditions} (hg : Generic P G)
    (x : C) : tape x ∈ extension P G ↔ tape x ∈ M := by
  apply no_new_real P A B S H hg
  intro i hi
  obtain ⟨n, rfl⟩ := mem_range.mp hi
  exact mem_omegaSet n.val

/-! ## Construction of the order inside the ground

The fixed starting assignment has the graph below. Its ground
enumerability is supplied separately from the forcing construction.
-/

def endpoints : Z :=
  range fun x : {x : C // E x} => pair (tape x.val) (tape (fun _ => false))

namespace Syntax

open IUActualGroundForcing.Membership

def enumGraph (u z f : Tm) : Fm :=
  both (Ab f fun e => Eb u fun i => Eb z fun y => equal e (pack i y))
    (both (Ab u fun i => Eb z fun y =>
      both (member (pack i y) f) (Ab z fun w => implies (member (pack i w) f) (equal w y)))
      (Ab z fun y => Eb u fun i => member (pack i y) f))

def partialGraph (r z : Tm) : Fm :=
  Ab r fun x => Ab r fun y => Ab r fun w =>
    implies (member (pack x y) z) (implies (member (pack x w) z) (equal y w))

inductive PosetClause where
  | carrier | order

def PosetClause.code : PosetClause → Formula
  | .carrier => (A fun u => A fun r => A fun l => A fun s =>
      separate s fun z => both (Ab l fun e => member e z)
        (both (partialGraph r z) (IUActualGroundForcing.Membership.E fun f => enumGraph u z f))) 0
  | .order => (A fun c => A fun s =>
      separate s fun e => Eb c fun p => Eb c fun q =>
        both (equal e (pack p q)) (Ab q fun x => member x p)) 0

theorem PosetClause.closed (c : PosetClause) : c.code.Scoped 0 := by
  cases c <;> decide

end Syntax

def ModelsPoset (M : Z) : Prop :=
  ∀ c : Syntax.PosetClause, c.code.Realize M []

def EnumGraph (u z f : Z) : Prop :=
  (∀ e ∈ f, ∃ i ∈ u, ∃ y ∈ z, e = pair i y) ∧
  (∀ i ∈ u, ∃ y ∈ z, pair i y ∈ f ∧ ∀ w ∈ z, pair i w ∈ f → w = y) ∧
  (∀ y ∈ z, ∃ i ∈ u, pair i y ∈ f)

def Functional (r z : Z) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, ∀ w ∈ r, pair x y ∈ z → pair x w ∈ z → y = w

structure PosetFragment (M : Z) : Prop where
  carrier : ∀ u ∈ M, ∀ r ∈ M, ∀ l ∈ M, ∀ s ∈ M,
    DecisionFormula.Separate M s (fun z =>
      (∀ e ∈ l, e ∈ z) ∧ Functional r z ∧ ∃ f ∈ M, EnumGraph u z f)
  order : ∀ c ∈ M, ∀ s ∈ M,
    DecisionFormula.Separate M s (fun e =>
      ∃ p ∈ c, ∃ q ∈ c, e = pair p q ∧ ∀ x ∈ q, x ∈ p)

include P in
theorem poset_separation (B : ModelsGround M) (H : ModelsPoset M) : PosetFragment M := by
  have eval (c : Syntax.PosetClause) : c.code.eval M [] :=
    (IUActualGroundForcing.Membership.realize_iff P (B.base P) c.code c.closed).mp (H c)
  exact ⟨eval .carrier, eval .order⟩

theorem enumerated_iff (z : Z) :
    Enumerated M z ↔ ∃ f ∈ M, EnumGraph omegaSet z f := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, hu, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨n, rfl⟩ := mem_range.mp he
      exact ⟨_, mem_omegaSet n, _, mem_range.mpr ⟨n, rfl⟩, rfl⟩
    · intro i hi
      obtain ⟨n, rfl⟩ := mem_range.mp hi
      exact ⟨_, mem_range.mpr ⟨n, rfl⟩, (seqCode_iff u n _).mpr rfl,
        fun w _ => (seqCode_iff u n w).mp⟩
    · intro y hy
      obtain ⟨n, rfl⟩ := mem_range.mp hy
      exact ⟨_, mem_omegaSet n, (seqCode_iff u n _).mpr rfl⟩
  · rintro ⟨f, hf, pureGraph, total, onto⟩
    choose u hu using fun n => total _ (mem_omegaSet n)
    have eq : f = seqCode u := by
      refine ZFSet.ext fun e => ?_
      constructor
      · intro he
        obtain ⟨i, hi, y, hy, rfl⟩ := pureGraph _ he
        obtain ⟨n, rfl⟩ := mem_range.mp hi
        exact (seqCode_iff u n y).mpr ((hu n).2.2 y hy he)
      · intro he
        obtain ⟨n, rfl⟩ := mem_range.mp he
        exact (hu n).2.1
    refine ⟨u, eq ▸ hf, ZFSet.ext fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := mem_range.mp hx
      exact (hu n).1
    · intro hx
      obtain ⟨i, hi, he⟩ := onto _ hx
      obtain ⟨n, rfl⟩ := mem_range.mp hi
      exact mem_range.mpr ⟨n, ((hu n).2.2 _ hx he).symm⟩

theorem tape_subset (x : C) : tape x ⊆ omegaSet := by
  intro i hi
  obtain ⟨n, rfl⟩ := mem_range.mp hi
  exact mem_omegaSet n.val

theorem subset_tape {s : Z} (hs : s ⊆ omegaSet) : ∃ x : C, tape x = s := by
  classical
  refine ⟨fun n => decide (digit n ∈ s), ZFSet.ext fun i => ?_⟩
  by_cases hi : i ∈ omegaSet
  · obtain ⟨n, rfl⟩ := mem_range.mp hi
    rw [mem_tape, decide_eq_true_eq]
  · exact ⟨fun h => (hi (tape_subset _ h)).elim, fun h => (hi (hs h)).elim⟩

theorem graph_functional (r : Z) (a : Assignment) : Functional r (graph a) := by
  intro x _ y _ w _ hy hw
  obtain ⟨p, h⟩ := mem_range.mp hy
  obtain ⟨q, k⟩ := mem_range.mp hw
  obtain ⟨ex, rfl⟩ := pair_inj.mp h
  obtain ⟨ex', rfl⟩ := pair_inj.mp k
  have eq := tape_inj (ex.trans ex'.symm)
  have hp := p.property
  rw [eq] at hp
  exact congrArg tape (Option.some.inj (hp.symm.trans q.property))

theorem endpoints_sub (a : Assignment) : endpoints ⊆ graph a := by
  intro e he
  obtain ⟨x, rfl⟩ := mem_range.mp he
  exact mem_graph.mpr (a.fixed _ x.property)

theorem to_assignment {r z : Z} (hr : ∀ w ∈ r, w ⊆ omegaSet)
    (hz : z ⊆ prod r r) (he : Enumerated M z) (hf : Functional r z)
    (hl : endpoints ⊆ z) : ∃ a, graph a = z := by
  classical
  let f (x : C) := if h : ∃ y : C, pair (tape x) (tape y) ∈ z then some h.choose else none
  have read (x y : C) : f x = some y ↔ pair (tape x) (tape y) ∈ z := by
    dsimp only [f]
    split
    · rename_i h
      constructor
      · intro hy
        rw [← Option.some.inj hy]
        exact h.choose_spec
      · intro hy
        have hi := pair_mem_prod.mp (hz h.choose_spec)
        have hj := pair_mem_prod.mp (hz hy)
        exact congrArg some (tape_inj (hf _ hi.1 _ hi.2 _ hj.2 h.choose_spec hy))
    · rename_i h
      exact ⟨(fun e => nomatch e), fun e => (h ⟨y, e⟩).elim⟩
  have small : {x | f x ≠ none}.Countable := by
    obtain ⟨u, _, hu⟩ := he
    let I (n : ℕ) := {x : C | ∃ y : C, pair (tape x) (tape y) = u n}
    have hs (n : ℕ) : (I n).Subsingleton := by
      rintro x ⟨y, hy⟩ w ⟨v, hv⟩
      exact tape_inj (pair_inj.mp (hy.trans hv.symm)).1
    refine (Set.countable_iUnion (fun n => (hs n).countable)).mono ?_
    intro x hx
    change f x ≠ none at hx
    cases e : f x with
    | none => exact (hx e).elim
    | some y =>
      have hy := (read x y).mp e
      rw [← hu] at hy
      obtain ⟨n, hn⟩ := mem_range.mp hy
      exact Set.mem_iUnion.mpr ⟨n, y, hn.symm⟩
  have fixed (x : C) (hx : E x) : f x = some (fun _ => false) :=
    (read x _).mpr (hl (mem_range.mpr ⟨⟨x, hx⟩, rfl⟩))
  let a : Assignment := ⟨f, small, fixed⟩
  refine ⟨a, ZFSet.ext fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨p, rfl⟩ := mem_range.mp hw
    exact (read _ _).mp p.property
  · intro hw
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_prod.mp (hz hw)
    obtain ⟨x, rfl⟩ := subset_tape (hr _ hs)
    obtain ⟨y, rfl⟩ := subset_tape (hr _ ht)
    exact mem_graph.mpr ((read _ _).mpr hw)

include P in
theorem bounded_pairs {r z : Z}
    (hr : ∀ w ∈ M, w ∈ r ↔ w ⊆ omegaSet) (hz : z ∈ M)
    (hp : ∀ e ∈ z, ∃ x y : C, e = pair (tape x) (tape y)) : z ⊆ prod r r := by
  intro e he
  obtain ⟨x, y, rfl⟩ := hp e he
  have hxy : ({tape x, tape y} : Z) ∈ M := P.down (P.down hz he) (mem_pair.mpr (.inr rfl))
  exact pair_mem_prod.mpr ⟨(hr _ (P.down hxy (mem_pair.mpr (.inl rfl)))).mpr (tape_subset x),
    (hr _ (P.down hxy (mem_pair.mpr (.inr rfl)))).mpr (tape_subset y)⟩

theorem endpoints_functional (r : Z) : Functional r endpoints := by
  intro x _ y _ w _ hy hw
  obtain ⟨_, h⟩ := mem_range.mp hy
  obtain ⟨_, k⟩ := mem_range.mp hw
  exact (pair_inj.mp h).2.symm.trans (pair_inj.mp k).2

include P in
theorem build_carrier (B : ModelsGround M) (H : PosetFragment M)
    (S : SequenceFragment M) (L : Enumerated M endpoints) :
    ∃ X ∈ M, endpoints ∈ X ∧
      ∀ z : Z, z ∈ X ↔ z ∈ M ∧ Enumerated M z ∧ ∃ a, graph a = z := by
  have hL : endpoints ∈ M := by
    obtain ⟨u, hu, he⟩ := L
    rw [← he]
    exact range_mem P (B.checkFragment P) S hu
  obtain ⟨r, hr, real⟩ := (B.base P).internal_power P S.omega_mem
  obtain ⟨s, hs, sub⟩ := (B.base P).internal_power P ((B.checkFragment P).prod hr hr)
  obtain ⟨X, hX, spec⟩ := H.carrier _ S.omega_mem _ hr _ hL _ hs
  refine ⟨X, hX, ?_, ?_⟩
  · refine (spec _ hL).mpr ⟨(sub _ hL).mpr (bounded_pairs P real hL ?_),
      fun _ h => h, endpoints_functional r, (enumerated_iff _).mp L⟩
    intro e he
    obtain ⟨x, rfl⟩ := mem_range.mp he
    exact ⟨x.val, fun _ => false, rfl⟩
  · intro z
    constructor
    · intro hz
      have h := P.down hX hz
      obtain ⟨hsub, hl, hf, he⟩ := (spec _ h).mp hz
      have enumZ := (enumerated_iff _).mpr he
      exact ⟨h, enumZ, to_assignment (fun w hw => (real w (P.down hr hw)).mp hw)
        ((sub _ h).mp hsub) enumZ hf (fun {e} h => hl e h)⟩
    · rintro ⟨hz, he, a, rfl⟩
      refine (spec _ hz).mpr ⟨(sub _ hz).mpr (bounded_pairs P real hz ?_),
        fun _ h => endpoints_sub a h, graph_functional r a, (enumerated_iff _).mp he⟩
      intro e h
      obtain ⟨p, rfl⟩ := mem_range.mp h
      exact ⟨p.val.1, p.val.2, rfl⟩

include P in
theorem build_order (B : ModelsGround M) (H : PosetFragment M) {X : Z} (hX : X ∈ M) :
    ∃ O ∈ M, O ⊆ prod X X ∧
      ∀ p q : ↥X, pair p.val q.val ∈ O ↔ q.val ⊆ p.val := by
  have prodX := (B.checkFragment P).prod hX hX
  obtain ⟨O, hO, spec⟩ := H.order _ hX _ prodX
  refine ⟨_, hO, fun {e} he => ((spec e (P.down hO he)).mp he).1, fun p q => ?_⟩
  have hpair := pair_mem_prod.mpr ⟨p.property, q.property⟩
  rw [spec _ (P.down prodX hpair)]
  constructor
  · rintro ⟨_, x, _, y, _, h, hsub⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp h
    exact fun {w} hw => hsub w hw
  · exact fun h => ⟨hpair, p.val, p.property, q.val, q.property, rfl, fun _ h' => h h'⟩

/-- The public elementary-ground lemmas take transitivity from an
InternalForcing. An empty relation on the empty set supplies just that
projection here. No generic over this auxiliary relation is used. -/
private def baseContext
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M) (S : SequenceFragment M) :
    InternalForcing M where
  down := down
  carrier := ∅
  orderCode := ∅
  carrier_mem := by simpa [digit] using down S.omega_mem (mem_omegaSet 0)
  order_mem := by simpa [digit] using down S.omega_mem (mem_omegaSet 0)
  order_sub := fun {_} he => (notMem_empty _ he).elim
  refl := fun p => (notMem_empty _ p.property).elim
  trans := fun {_ _ _} h _ => (notMem_empty _ h).elim

/-- Produce the nonempty, internally coded assignment order, including
its weakest condition. No input poset, closure or decision property. -/
theorem assignment_order
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (S : SequenceFragment M) (L : Enumerated M endpoints)
    (H : ModelsPoset M) :
    ∃ Q : InternalForcing M, Assigned Q ∧
      ∃ e : Q.Conditions, e.val = endpoints ∧ ∀ p : Q.Conditions, Q.le p e := by
  let T := baseContext down S
  have sep := poset_separation T B H
  obtain ⟨X, hX, hL, carrier⟩ := build_carrier T B sep S L
  obtain ⟨O, hO, sub, order⟩ := build_order T B sep hX
  let Q : InternalForcing M := {
    down := down
    carrier := X
    orderCode := O
    carrier_mem := hX
    order_mem := hO
    order_sub := sub
    refl := fun p => (order p p).mpr (fun _ he => he)
    trans := fun {p q r} hpq hqr => (order p r).mpr (fun _ he =>
      (order p q).mp hpq ((order q r).mp hqr he)) }
  refine ⟨Q, ⟨carrier, order⟩, ⟨endpoints, hL⟩, rfl, fun p => (order _ _).mpr ?_⟩
  obtain ⟨a, ha⟩ := ((carrier _).mp p.property).2.2
  change endpoints ⊆ p.val
  rw [← ha]
  exact endpoints_sub a

/-- A set in M for the order and its relation, the fixed first condition,
closure for all ground sequences and preservation for arbitrary
subsets of ω in every supplied generic extension of this same order. -/
theorem assignment_order_preserves
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (S : SequenceFragment M) (L : Enumerated M endpoints)
    (H : ModelsPoset M) (K : ModelsSeparation M) :
    ∃ Q : InternalForcing M, Assigned Q ∧
      (∃ e : Q.Conditions, e.val = endpoints ∧ ∀ p : Q.Conditions, Q.le p e) ∧
      (∀ u : ℕ → Q.Conditions, seqCode (fun n => (u n).val) ∈ M →
        (∀ n, Q.le (u (n+1)) (u n)) →
        ∃ q : Q.Conditions, q.val = sUnion (range fun n => (u n).val) ∧ ∀ n, Q.le q (u n)) ∧
      ∀ G : Set Q.Conditions, Generic Q G → ∀ x : Z, x ⊆ omegaSet →
        (x ∈ extension Q G ↔ x ∈ M) := by
  obtain ⟨Q, A, e⟩ := assignment_order down B S L H
  exact ⟨Q, A, e, closed_in_ground Q A (B.checkFragment Q) S,
    fun _ hg _ hx => no_new_real Q A B S K hg hx⟩

/-! ## Reading the first generic

Two small Separation instances suffice to append one pair to an
enumerated graph and to code the domain requirement on each old input.
-/
namespace Syntax

open IUActualGroundForcing.Membership

inductive ReadClause where
  | insert | domain

def ReadClause.code : ReadClause → Formula
  | .insert => (A fun u => A fun a => A fun f => A fun s =>
      separate s fun z => Eb u fun i => Eb a fun x => Eb a fun y =>
        both (equal z (pack i (pack x y))) (member (pack i y) f)) 0
  | .domain => (A fun c => A fun x =>
      separate c fun p => IUActualGroundForcing.Membership.E fun y =>
        member (pack x y) p) 0

theorem ReadClause.closed (c : ReadClause) : c.code.Scoped 0 := by
  cases c <;> decide

end Syntax

def ModelsRead (M : Z) : Prop :=
  ∀ c : Syntax.ReadClause, c.code.Realize M []

structure ReadFragment (M : Z) : Prop where
  adjoin : ∀ u ∈ M, ∀ a ∈ M, ∀ f ∈ M, ∀ s ∈ M,
    DecisionFormula.Separate M s (fun z =>
      ∃ i ∈ u, ∃ x ∈ a, ∃ y ∈ a, z = pair i (pair x y) ∧ pair i y ∈ f)
  domain : ∀ c ∈ M, ∀ x ∈ M,
    DecisionFormula.Separate M c (fun p => ∃ y ∈ M, pair x y ∈ p)

include P in
theorem read_separation (B : ModelsGround M) (H : ModelsRead M) : ReadFragment M := by
  have eval (c : Syntax.ReadClause) : c.code.eval M [] :=
    (IUActualGroundForcing.Membership.realize_iff P (B.base P) c.code c.closed).mp (H c)
  exact ⟨eval .insert, eval .domain⟩

include P in
theorem adjoin_enum (B : CheckFragment M) (S : SequenceFragment M) (R : ReadFragment M)
    {z e : Z} (hz : z ∈ M) (he : e ∈ M) (h : Enumerated M z) :
    insert e z ∈ M ∧ Enumerated M (insert e z) := by
  obtain ⟨u, hu, rfl⟩ := h
  let a := insert e (range u)
  have ha : a ∈ M := by
    have eq : a = ({e} : Z) ∪ range u := ZFSet.ext fun _ => by
      simp [a, mem_insert_iff, mem_union]
    rw [eq]
    exact B.union (B.singleton he) hz
  have hp := B.prod S.omega_mem (B.prod ha ha)
  obtain ⟨D, hD, hd⟩ := R.adjoin _ S.omega_mem _ ha _ hu _ hp
  have serial : ∀ i ∈ omegaSet, ∀ x ∈ a, ∃ y ∈ a, pair i (pair x y) ∈ D := by
    intro i hi x hx
    obtain ⟨n, rfl⟩ := mem_range.mp hi
    have hy : u n ∈ a := mem_insert_of_mem _ (mem_range.mpr ⟨n, rfl⟩)
    have hprod := pair_mem_prod.mpr ⟨hi, pair_mem_prod.mpr ⟨hx, hy⟩⟩
    exact ⟨_, hy, (hd _ (P.down hp hprod)).mpr
      ⟨hprod, _, hi, _, hx, _, hy, rfl, (seqCode_iff u n _).mpr rfl⟩⟩
  obtain ⟨v, hv, hv0, hva, hstep⟩ := S.dc _ ha _ hD _ (mem_insert e _) serial
  have eq (n : ℕ) : v (n+1) = u n := by
    obtain ⟨i, _, x, _, y, _, hi, hxy⟩ := ((hd _ (P.down hD (hstep n))).mp (hstep n)).2
    obtain ⟨rfl, hh⟩ := pair_inj.mp hi
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hh
    exact (seqCode_iff u n _).mp hxy
  refine ⟨ha, v, hv, ZFSet.ext fun w => ?_⟩
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := mem_range.mp h
    exact hva n
  · intro h
    rcases mem_insert_iff.mp h with rfl | h
    · exact mem_range.mpr ⟨0, hv0⟩
    · obtain ⟨n, rfl⟩ := mem_range.mp h
      exact mem_range.mpr ⟨n+1, eq n⟩

theorem old_pair (p : P.Conditions) {x y : Z} (h : pair x y ∈ p.val) : x ∈ M ∧ y ∈ M := by
  have hs : ({x,y} : Z) ∈ M := P.down (P.down (P.down P.carrier_mem p.property) h)
    (mem_pair.mpr (.inr rfl))
  exact ⟨P.down hs (mem_pair.mpr (.inl rfl)), P.down hs (mem_pair.mpr (.inr rfl))⟩

theorem extend_domain (A : Assigned P) (H : ModelsGround M) (S : SequenceFragment M)
    (R : ReadFragment M) (p : P.Conditions) {x : C} (hx : tape x ∈ M) :
    ∃ q : P.Conditions, P.le q p ∧ ∃ y ∈ M, pair (tape x) y ∈ q.val := by
  have B := H.checkFragment P
  obtain ⟨hp, he, a, ha⟩ := (A.carrier _).mp p.property
  by_cases assigned : ∃ y : C, a.val x = some y
  · obtain ⟨y, hy⟩ := assigned
    have h : pair (tape x) (tape y) ∈ p.val := by rw [← ha]; exact mem_graph.mpr hy
    exact ⟨p, P.refl p, _, (old_pair P p h).2, h⟩
  let z : C := fun _ => false
  let e := pair (tape x) (tape z)
  have hz : tape z ∈ M := by
    have h : pair (tape z) (tape z) ∈ p.val := by
      rw [← ha]
      exact mem_graph.mpr (a.fixed z ⟨0, false, fun _ _ => rfl⟩)
    exact (old_pair P p h).2
  obtain ⟨hM, enum⟩ := adjoin_enum P B S R hp (B.pair hx hz) he
  obtain ⟨r, hr, real⟩ := (H.base P).internal_power P S.omega_mem
  have sub : insert e p.val ⊆ prod r r := by
    refine bounded_pairs P real hM ?_
    intro s hs
    rcases mem_insert_iff.mp hs with rfl | h
    · exact ⟨x, z, rfl⟩
    · rw [← ha] at h
      obtain ⟨w, rfl⟩ := mem_range.mp h
      exact ⟨_, _, rfl⟩
  have free (w : Z) (hw : pair (tape x) w ∈ p.val) : False := by
    rw [← ha] at hw
    obtain ⟨v, hv⟩ := mem_range.mp hw
    have h := v.property
    rw [tape_inj (pair_inj.mp hv).1] at h
    exact assigned ⟨_, h⟩
  have func : Functional r (insert e p.val) := by
    intro i hi y hy w hw h1 h2
    rcases mem_insert_iff.mp h1 with h1 | h1 <;> rcases mem_insert_iff.mp h2 with h2 | h2
    · exact (pair_inj.mp (h1.trans h2.symm)).2
    · rw [(pair_inj.mp h1).1] at h2
      exact (free w h2).elim
    · rw [(pair_inj.mp h2).1] at h1
      exact (free y h1).elim
    · rw [← ha] at h1 h2
      exact graph_functional r a i hi y hy w hw h1 h2
  have ends : endpoints ⊆ insert e p.val := by
    rw [← ha]
    exact fun _ he' => mem_insert_of_mem _ (endpoints_sub a he')
  have mem := (A.carrier _).mpr ⟨hM, enum,
    to_assignment (fun w hw => (real _ (P.down hr hw)).mp hw) sub enum func ends⟩
  exact ⟨⟨_, mem⟩, (A.order _ _).mpr (fun _ h => mem_insert_of_mem _ h), _, hz, mem_insert e _⟩

theorem old_iff (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (R : ModelsRead M) (p : P.Conditions) (x : C) :
    tape x ∈ M ↔ ∃ a : Assignment, graph a ∈ P.carrier ∧ a.val x ≠ none := by
  constructor
  · intro hx
    obtain ⟨q, _, y, _, hy⟩ := extend_domain P A B S (read_separation P B R) p hx
    obtain ⟨a, ha⟩ := ((A.carrier _).mp q.property).2.2
    refine ⟨a, ha.symm ▸ q.property, ?_⟩
    rw [← ha] at hy
    obtain ⟨v, hv⟩ := mem_range.mp hy
    have h := v.property
    rw [tape_inj (pair_inj.mp hv).1] at h
    simp [h]
  · rintro ⟨a, ha, hx⟩
    cases hy : a.val x with
    | none => exact (hx hy).elim
    | some y => exact (old_pair P ⟨_, ha⟩ (mem_graph.mpr hy)).1

theorem meet_domain (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (R : ModelsRead M) {G : Set P.Conditions} (hg : Generic P G)
    {x : C} (hx : tape x ∈ M) :
    ∃ p ∈ G, ∃ y : C, pair (tape x) (tape y) ∈ p.val := by
  have sep := read_separation P B R
  obtain ⟨D, hD, hd⟩ := sep.domain _ P.carrier_mem _ hx
  have sub : D ⊆ P.carrier := fun z hz => ((hd z (P.down hD hz)).mp hz).1
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D := by
    obtain ⟨q, he, hq⟩ := extend_domain P A B S sep p hx
    exact ⟨_, he, (hd _ (P.down P.carrier_mem q.property)).mpr ⟨q.property, hq⟩⟩
  obtain ⟨p, hp, hd'⟩ := hg.meets hD sub dense
  obtain ⟨y, _, hy⟩ := ((hd _ (P.down hD hd')).mp hd').2
  obtain ⟨a, ha⟩ := ((A.carrier _).mp p.property).2.2
  rw [← ha] at hy
  obtain ⟨v, hv⟩ := mem_range.mp hy
  refine ⟨p, hp, v.val.2, ?_⟩
  rw [← ha, ← tape_inj (pair_inj.mp hv).1]
  exact mem_graph.mpr v.property

/-- The union of the supplied first generic has domain *exactly* the old
tapes. The function F represents it there. Values off that domain are unused. -/
theorem first_generic (A : Assigned P) (B : ModelsGround M) (S : SequenceFragment M)
    (R : ModelsRead M) {G : Set P.Conditions} (hg : Generic P G) :
    ∃ F : C → C, (∀ x, E x → F x = fun _ => false) ∧
      (∀ x, tape x ∈ M → tape (F x) ∈ M) ∧
      (∀ x y : C, pair (tape x) (tape y) ∈ sUnion (filterSet P G) ↔ tape x ∈ M ∧ F x = y) ∧
      sUnion (filterSet P G) =
        range (fun x : {x : C // tape x ∈ M} => pair (tape x.val) (tape (F x.val))) := by
  classical
  let U := sUnion (filterSet P G)
  have expose (z : Z) : z ∈ U ↔ ∃ p ∈ G, z ∈ p.val := by
    dsimp only [U]
    rw [mem_sUnion]
    constructor
    · rintro ⟨t, ht, hz⟩
      obtain ⟨p, rfl⟩ := mem_range.mp ht
      exact ⟨_, p.property, hz⟩
    · rintro ⟨p, hp, hz⟩
      exact ⟨_, (mem_filterSet P G p).mpr hp, hz⟩
  have uniq (x y z : C) (h : pair (tape x) (tape y) ∈ U)
      (k : pair (tape x) (tape z) ∈ U) : y = z := by
    obtain ⟨p, hp, hy⟩ := (expose _).mp h
    obtain ⟨q, hq, hz⟩ := (expose _).mp k
    obtain ⟨r, _, er, es⟩ := hg.directed hp hq
    have ky := (A.order _ _).mp er hy
    have kz := (A.order _ _).mp es hz
    obtain ⟨a, ha⟩ := ((A.carrier _).mp r.property).2.2
    rw [← ha] at ky kz
    exact Option.some.inj ((mem_graph.mp ky).symm.trans (mem_graph.mp kz))
  have total (x : C) (hx : tape x ∈ M) : ∃ y : C, pair (tape x) (tape y) ∈ U := by
    obtain ⟨p, hp, y, hy⟩ := meet_domain P A B S R hg hx
    exact ⟨y, (expose _).mpr ⟨_, hp, hy⟩⟩
  let F (x : C) : C := if h : tape x ∈ M then (total x h).choose else fun _ => false
  have read (x : C) (hx : tape x ∈ M) : pair (tape x) (tape (F x)) ∈ U := by
    dsimp only [F]
    rw [dite_eq_left hx]
    exact (total x hx).choose_spec
  have iffPair (x y : C) : pair (tape x) (tape y) ∈ U ↔ tape x ∈ M ∧ F x = y := by
    constructor
    · intro h
      obtain ⟨p, _, hp⟩ := (expose _).mp h
      have hx := (old_pair P p hp).1
      exact ⟨hx, uniq _ _ _ (read x hx) h⟩
    · rintro ⟨hx, rfl⟩
      exact read x hx
  refine ⟨F, ?_, ?_, iffPair, ZFSet.ext fun z => ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := hg.nonempty
    obtain ⟨a, ha⟩ := ((A.carrier _).mp p.property).2.2
    exact ((iffPair x _).mp ((expose _).mpr
      ⟨p, hp, by rw [← ha]; exact mem_graph.mpr (a.fixed x hx)⟩)).2
  · intro x hx
    obtain ⟨p, _, hp⟩ := (expose _).mp (read x hx)
    exact (old_pair P p hp).2
  · constructor
    · intro hz
      obtain ⟨p, _, hp⟩ := (expose _).mp hz
      obtain ⟨a, ha⟩ := ((A.carrier _).mp p.property).2.2
      rw [← ha] at hp
      obtain ⟨v, rfl⟩ := mem_range.mp hp
      obtain ⟨hx, eq⟩ := (iffPair _ _).mp hz
      exact mem_range.mpr ⟨⟨v.val.1, hx⟩, congrArg (fun y => pair (tape v.val.1) (tape y)) eq⟩
    · intro hz
      obtain ⟨x, rfl⟩ := mem_range.mp hz
      exact read _ x.property

end IU13B.First.Ground
end
