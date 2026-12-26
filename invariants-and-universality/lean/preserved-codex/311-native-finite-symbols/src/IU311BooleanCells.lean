import IU311UnaryTests
import IU311NativeCross

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrdinalReadout IU311Omit IU311UnaryBlocks IU311NativeCross
open scoped Classical IU311FiniteSymbols Topology

namespace IU311BooleanCells

def Cell {r : ℕ} (L : Fin r → Set Cantor) (M : Finset (Fin r)) : Set Cantor :=
  {w | (∃ i, w ∈ L i) ∧ ∀ i, w ∈ L i ↔ i ∈ M}

variable {Q : Type*} [MeasurableSpace Q] {r : ℕ}

def candidate (L : Fin r → Q → Padded) (k : ℕ) (q : Q) : Option Cantor :=
  if h : (Nat.unpair k).1 < r then L ⟨(Nat.unpair k).1,h⟩ q (Nat.unpair k).2 else none

theorem candidate_measurable {L : Fin r → Q → Padded} (hL : ∀ i, Measurable (L i)) (k : ℕ) :
    Measurable (candidate L k) := by
  unfold candidate
  by_cases h : (Nat.unpair k).1 < r
  · simp only [dite_eq_left h]
    exact (hL _).eval
  · simp only [dite_eq_right h]
    exact measurable_const

omit [MeasurableSpace Q] in
theorem candidate_exact {L : Fin r → Q → Padded} (q : Q) (w : Cantor) :
    (∃ k, candidate L k q = some w) ↔ ∃ i, w ∈ denote (L i q) := by
  constructor
  · rintro ⟨k,hk⟩
    unfold candidate at hk
    split at hk
    · exact ⟨_,(Nat.unpair k).2,hk⟩
    · cases hk
  · rintro ⟨i,k,hk⟩
    exact ⟨Nat.pair i.val k,by simpa [candidate,Nat.unpair_pair,i.isLt] using hk⟩

noncomputable def codedCell (L : Fin r → Q → Padded) (M : Finset (Fin r)) (q : Q) : Padded :=
  fun k =>
    if ∀ i, optPayload (candidate L k q) ∈ denote (L i q) ↔ i ∈ M then
      candidate L k q else none

theorem codedCell_measurable {L : Fin r → Q → Padded} (hL : ∀ i, Measurable (L i))
    (M : Finset (Fin r)) : Measurable (codedCell L M) := by
  apply measurable_pi_iff.mpr
  intro k
  apply Measurable.ite _ (candidate_measurable hL k) measurable_const
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h : MeasurableSet {q | optPayload (candidate L k q) ∈ denote (L i q)} :=
    (memberBorel (L i) (hL i)).preimage
      (measurable_id.prodMk (optPayload_measurable.comp (candidate_measurable hL k)))
  by_cases e : i ∈ M
  · simpa only [e,iff_true] using h
  · have e' : {q | optPayload (candidate L k q) ∈ denote (L i q) ↔ i ∈ M} =
        {q | optPayload (candidate L k q) ∈ denote (L i q)}ᶜ := by ext q; simp [e]
    rw [e']
    exact h.compl

omit [MeasurableSpace Q] in
theorem codedCell_read (L : Fin r → Q → Padded) (M : Finset (Fin r)) (q : Q) :
    denote (codedCell L M q) = Cell (fun i => denote (L i q)) M := by
  ext w
  constructor
  · rintro ⟨k,hk⟩
    unfold codedCell at hk
    split at hk
    · rename_i hp
      refine ⟨(candidate_exact q w).mp ⟨k,hk⟩,?_⟩
      simpa only [hk,optPayload_some] using hp
    · cases hk
  · rintro ⟨he,hp⟩
    obtain ⟨k,hk⟩ := (candidate_exact q w).mpr he
    refine ⟨k,?_⟩
    unfold codedCell
    rw [ite_eq_left]
    · exact hk
    · simpa only [hk,optPayload_some] using hp

abbrev UnaryKey {K : Type} (m : K → ℕ) := {k : K // m k = 1}

abbrev CellKey {K : Type} (m : K → ℕ) :=
  (r : ℕ) × (Fin r → UnaryKey m) × Finset (Fin r)

noncomputable def slotList {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (c : CellKey m) (x : X) (i : Fin c.1) : Xh :=
  (H (c.2.1 i).val).value (unaryTuple (c.2.1 i).property x)

theorem Cell_countable (L : Fin r → Xh) (M : Finset (Fin r)) :
    (Cell (fun i => (L i).val) M).Countable :=
  (Set.countable_iUnion (fun i : Fin r => (L i).property)).mono (fun _ h => mem_iUnion.mpr h.1)

noncomputable def cellValue {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (c : CellKey m) (x : X) : Xh :=
  ⟨Cell (fun i => (slotList H c x i).val) c.2.2,Cell_countable (slotList H c x) c.2.2⟩

/-- Every exact finite Boolean cell inside the union is itself a genuine
unary list with a Borel lift on the original padded representation. -/
noncomputable def cellObservation {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (c : CellKey m) : ListObservation 1 := by
  let L (i : Fin c.1) (q : PaddedTuple 1) := (H (c.2.1 i).val).lift (fun _ => q 0)
  have hL (i : Fin c.1) : Measurable (L i) :=
    (H (c.2.1 i).val).borel.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply 0)
  refine ⟨fun t => cellValue H c (t 0),codedCell L c.2.2,codedCell_measurable hL _,?_⟩
  intro q t ht
  have e (i : Fin c.1) : denote (L i q) = (slotList H c (t 0) i).val :=
    (H (c.2.1 i).val).computes (fun _ => ht 0)
  exact (codedCell_read L c.2.2 q).trans (congrArg (fun R => Cell R c.2.2) (funext e))

theorem different_cells_disjoint {L : Fin r → Set Cantor} {M N : Finset (Fin r)}
    (h : M ≠ N) : Disjoint (Cell L M) (Cell L N) := by
  rw [Set.disjoint_left]
  intro z e f
  apply h
  ext i
  exact ((e.2 i).symm.trans (f.2 i))

def extendArity {K : Type} (m : K → ℕ) : K ⊕ CellKey m → ℕ :=
  Sum.elim m (fun _ => 1)

noncomputable def extendLists {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (k : K ⊕ CellKey m) : ListObservation (extendArity m k) :=
  match k with
  | Sum.inl j => H j
  | Sum.inr c => cellObservation H c

end IU311BooleanCells

#print axioms IU311BooleanCells.codedCell_read
#print axioms IU311BooleanCells.cellObservation
#print axioms IU311BooleanCells.different_cells_disjoint
