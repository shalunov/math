module

public import LNEnumerate
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.DJK

abbrev Cantor := ℕ → Bool

/-- A finite class is listed canonically, but a raw witness for the finite
list can be a sequence of indices from an arbitrary total Borel chart.
The chosen list of indices has Borel fibers even when chart indices repeat. -/
structure PresentedRows {X : Type*} [MeasurableSpace X] (F : Setoid X) where
  enumerate : ℕ → X → X
  measurable_enum : ∀ j, Measurable (enumerate j)
  indexList : X → List ℕ
  measurable_indexList : ∀ l, MeasurableSet {x | indexList x = l}
  mem_row : ∀ x z, z ∈ (indexList x).map (fun j => enumerate j x) ↔ F x z
  row_invariant : ∀ x y, F x y →
    (indexList x).map (fun j => enumerate j x) = (indexList y).map (fun j => enumerate j y)

def PresentedRows.row {X : Type*} [MeasurableSpace X] {F : Setoid X}
    (r : PresentedRows F) (x : X) : List X :=
  (r.indexList x).map (fun j => r.enumerate j x)

theorem measurable_lex_compare {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f g : X → Y} (ℓ : Y → Cantor) (hℓ : Measurable ℓ)
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | toLex (ℓ (f x)) < toLex (ℓ (g x))} := by
  let A (i : ℕ) := {x | ∀ j : ℕ, j < i → ℓ (f x) j = ℓ (g x) j}
  let B (i : ℕ) := {x | ℓ (f x) i = false} ∩ {x | ℓ (g x) i = true}
  have hA (i : ℕ) : MeasurableSet (A i) := by
    rw [show A i = ⋂ j ∈ {j : ℕ | j < i}, {x | ℓ (f x) j = ℓ (g x) j} by ext x; simp [A]]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp (hℓ.comp hf))
        ((measurable_pi_apply j).comp (hℓ.comp hg))
  have hB (i : ℕ) : MeasurableSet (B i) :=
    (((measurable_pi_apply i).comp (hℓ.comp hf)) (measurableSet_singleton false)).inter
      (((measurable_pi_apply i).comp (hℓ.comp hg)) (measurableSet_singleton true))
  have he : {x | toLex (ℓ (f x)) < toLex (ℓ (g x))} = ⋃ i, A i ∩ B i := by
    ext x
    change Pi.Lex (· < ·) (· < ·) (ℓ (f x)) (ℓ (g x)) ↔ _
    simp [Pi.Lex, A, B, Bool.lt_iff]
  rw [he]
  exact MeasurableSet.iUnion fun i => (hA i).inter (hB i)

/-- The finite class records used in Hjorth's proof of DJK. The Borel
selector is explicitly a least finite index word satisfying both coverage
and canonical strict lexicographic order. -/
theorem exists_presentedRows {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (hB : MeasurableSet {p : X × X | F p.1 p.2})
    (hFin : ∀ x, {y | F x y}.Finite) :
    Nonempty (PresentedRows F) := by
  classical
  obtain ⟨ℓ,hℓ,hℓi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let : LinearOrder X := LinearOrder.lift' (fun x => toLex (ℓ x)) (toLex.injective.comp hℓi)
  obtain ⟨e,he,hcov⟩ := LusinNovikov.exists_total_borel_enumerator hB
    (fun x => (hFin x).countable) (fun x => ⟨x,F.refl x⟩)
  obtain ⟨code,hcode⟩ := exists_surjective_nat (List ℕ)
  let good (x : X) (l : List ℕ) : Prop :=
    (l.map (fun j => e j x)).Pairwise (· < ·) ∧
      ∀ j : ℕ, e j x ∈ l.map (fun j => e j x)
  have hlt (a b : ℕ) : MeasurableSet {x | e a x < e b x} :=
    measurable_lex_compare ℓ hℓ (he a) (he b)
  have hPair (l : List ℕ) : MeasurableSet {x | (l.map (fun j => e j x)).Pairwise (· < ·)} := by
    induction l with
    | nil =>
      simpa only [List.map_nil,List.Pairwise.nil,Set.ofPred_true] using (MeasurableSet.univ (α := X))
    | cons j l ih =>
      have hBoth : MeasurableSet {x | ∀ k ∈ l, e j x < e k x} := by
        rw [show {x | ∀ k ∈ l, e j x < e k x} =
          ⋂ k ∈ {k | k ∈ l}, {x | e j x < e k x} by ext x; simp]
        exact MeasurableSet.biInter (Set.to_countable _) fun b _ => hlt j b
      have hEq : {x | ((j :: l).map (fun b => e b x)).Pairwise (· < ·)} =
          {x | ∀ k ∈ l, e j x < e k x} ∩ {x | (l.map (fun b => e b x)).Pairwise (· < ·)} := by
        ext x
        simp only [mem_inter_iff,mem_ofPred_eq,List.pairwise_map,List.pairwise_cons]
      rw [hEq]
      exact hBoth.inter ih
  have hCover (l : List ℕ) : MeasurableSet {x | ∀ j : ℕ, e j x ∈ l.map (fun b => e b x)} := by
    rw [show {x | ∀ j : ℕ, e j x ∈ l.map (fun b => e b x)} =
      ⋂ j : ℕ, ⋃ k ∈ {k | k ∈ l}, {x | e k x = e j x} by ext x; simp [List.mem_map]]
    exact MeasurableSet.iInter fun j => MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
      measurableSet_eq_fun (he k) (he j)
  have hGood (l : List ℕ) : MeasurableSet {x | good x l} := (hPair l).inter (hCover l)
  have hex (x : X) : ∃ n, good x (code n) := by
    let s := (hFin x).toFinset
    let row := s.sort (· ≤ ·)
    let pick (z : X) : ℕ := if hz : F x z then Classical.choose ((hcov x z).mp hz) else 0
    have hRow (z : X) : z ∈ row ↔ F x z := by
      simp [row,s]
    have hChoice : (row.map pick).map (fun j => e j x) = row := by
      calc
        _ = row.map id := by
          rw [List.map_map]
          refine List.map_congr_left (fun z hz => ?_)
          have hh := (hRow z).mp hz
          simpa only [comp_apply,pick,dite_eq_left hh,id_eq] using Classical.choose_spec ((hcov x z).mp hh)
        _ = row := List.map_id row
    obtain ⟨n,hn⟩ := hcode (row.map pick)
    refine ⟨n,?_⟩
    change ((code n).map (fun j => e j x)).Pairwise (· < ·) ∧ _
    rw [hn,hChoice]
    exact ⟨(Finset.sortedLT_sort s).pairwise,fun j => (hRow _).mpr ((hcov _ _).mpr ⟨j,rfl⟩)⟩
  let pick (x : X) := Nat.find (hex x)
  have hpick : Measurable pick := measurable_find hex (fun n => hGood (code n))
  have hSpec (x : X) : good x (code (pick x)) := Nat.find_spec (hex x)
  have hMem (x z : X) : z ∈ (code (pick x)).map (fun j => e j x) ↔ F x z := by
    constructor
    · intro hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact (hcov _ _).mpr ⟨j,rfl⟩
    · intro hz
      obtain ⟨j,rfl⟩ := (hcov _ _).mp hz
      exact (hSpec x).2 j
  refine ⟨⟨e,he,code ∘ pick,fun l => ?_,hMem,fun x y hxy => ?_⟩⟩
  · exact hpick (Set.to_countable {n : ℕ | code n = l}).measurableSet
  · exact List.Pairwise.eq_of_mem_iff (hSpec x).1 (hSpec y).1
      (fun z => (hMem x z).trans ((show F x z ↔ F y z from
        ⟨fun hx => F.trans (F.symm hxy) hx,fun hy => F.trans hxy hy⟩).trans (hMem y z).symm))

end InvariantsUniversality.DJK
end
