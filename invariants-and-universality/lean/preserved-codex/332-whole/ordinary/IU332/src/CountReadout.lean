import CountBorel
import CountRows

/-! §3.3.2. A coloring on the unordered family and a Borel lift to nested
enumerations. Each nonblank row represents a countably infinite set of reals.
A row full of blanks can be used to omit an outer entry. -/
namespace InvariantsUniversality.CountArity
open Set Function
open scoped Classical

abbrev X := {s : Set Cantor // s.Countable ∧ s.Infinite}

def Family (S : Set (Set Cantor)) : Prop :=
  S.Countable ∧ S.Infinite ∧ ∀ s ∈ S, s.Countable ∧ s.Infinite

def active : Set Row := {a | (read a).Infinite}

def rows (b : ℕ → Row) : Set (Set Cantor) := listed read active b

/-- Partial finite rows are excluded on genuine codes. Outside the domain,
the total Borel extension simply ignores them. -/
def Valid (b : ℕ → Row) : Prop :=
  (∀ i, read (b i) = ∅ ∨ b i ∈ active) ∧ (rows b).Infinite

noncomputable def readout (b : ℕ → Row) : Cantor := color Comp (rows b)

theorem valid_borel : MeasurableSet {b | Valid b} := by
  let a : Row := fun _ => none
  have ha : read a = ∅ := by ext x; simp [read,a]
  have em : MeasurableSet {a : Row | read a = ∅} := by
    rw [← ha]
    exact eq_borel.preimage (f := fun x => (x,a)) (measurable_id.prodMk measurable_const)
  have h : MeasurableSet {b : ℕ → Row | ∀ i, read (b i) = ∅ ∨ b i ∈ active} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (em.union read_infinite).preimage (measurable_pi_apply i)
  exact h.inter (listed_infinite eq_borel read_infinite)

theorem rows_family {b : ℕ → Row} (h : Valid b) : Family (rows b) := by
  refine ⟨listed_countable _ _ _,h.2,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨read_countable _,hi⟩

theorem rows_present {S : Set (Set Cantor)} (h : Family S) :
    ∃ b : ℕ → Row, Valid b ∧ rows b = S := by
  obtain ⟨t,ht⟩ := h.1.exists_eq_range h.2.1.nonempty
  have ht' (i : ℕ) := h.2.2 (t i) (ht.symm ▸ mem_range_self i)
  choose b hb using fun i => exists_read (ht' i).1
  have act (i : ℕ) : b i ∈ active := by
    change (read (b i)).Infinite
    rw [hb i]
    exact (ht' i).2
  have e : rows b = S := by
    rw [ht]
    ext s
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,(hb i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,act i,hb i⟩
  exact ⟨b,⟨fun i => Or.inr (act i),e.symm ▸ h.2.1⟩,e⟩

/-- The rooted Borel test used at each output bit, including arbitrary repetitions. -/
theorem bit_test (b : ℕ → Row) (n : ℕ) :
    readout b n = true ↔ ∃ i, rooted Comp read active b i (2*n+3) := by
  rw [readout,color_true]
  exact size_iff_rooted

theorem rooted_comparison_borel (i k : ℕ) :
    MeasurableSet {b : ℕ → Row | rooted Comp read active b i k} :=
  rooted_borel eq_borel comp_borel read_infinite i k

theorem readout_borel : Measurable readout :=
  color_borel eq_borel comp_borel read_infinite

/-- All presentations of the same family, including arbitrary changes to
the repetitions within each row and among rows, have the same answer. -/
theorem readout_independent {b c : ℕ → Row} (h : rows b = rows c) : readout b = readout c :=
  congrArg (color Comp) h

theorem reindex (b : ℕ → Row) (σ : ℕ → ℕ) (τ : ℕ → ℕ → ℕ)
    (hs : Surjective σ) (ht : ∀ i, Surjective (τ i)) :
    readout (fun i => b (σ i) ∘ τ i) = readout b := by
  have inner (i : ℕ) : read (b (σ i) ∘ τ i) = read (b (σ i)) := by
    ext x
    constructor
    · rintro ⟨j,e⟩
      exact ⟨τ i j,e⟩
    · rintro ⟨j,e⟩
      obtain ⟨l,rfl⟩ := ht i j
      exact ⟨l,e⟩
  apply readout_independent
  apply Eq.trans _ (listed_reindex read active b hs)
  ext x
  simp only [rows,listed,active,mem_ofPred_eq,inner,comp_apply]

end InvariantsUniversality.CountArity
