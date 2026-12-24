import IUHyperfiniteStageStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory MeasurableSpace
open scoped ENNReal Topology
open JPCube (Cantor fairHaar)

universe u
section
variable {X : Type u} [MeasurableSpace X]
variable {F G : Setoid X} {K : Set (X × Cantor)}

open scoped HyperfiniteFlips

abbrev Proposal := ℕ × List Word

def proposalTail (d : DJK.PresentedRows G) (s : Stage F K)
    (x : X) (c : Proposal) : Set Cantor :=
  {z | ∀ i < (d.row x).length,
    (rowRead d i x,(s.word (rowRead d i x) ++ c.2[i]?.getD []).fill z) ∈ K}

def GoodProposal (d : DJK.PresentedRows G) (s : Stage F K) (x : X) (c : Proposal) : Prop :=
  (∀ i < (d.row x).length,
    (s.word (rowRead d i x)).length < c.1 ∧
      (s.word (rowRead d i x)).length + (c.2[i]?.getD []).length = c.1) ∧
  (∀ i < (d.row x).length, ∀ j < (d.row x).length,
    F (rowRead d i x) (rowRead d j x) → c.2[i]?.getD [] = c.2[j]?.getD []) ∧
  0 < fairHaar (proposalTail d s x c)

theorem GoodProposal.invariant (d : DJK.PresentedRows G) (s : Stage F K)
    {x y : X} (hxy : G x y) (c : Proposal) :
    GoodProposal d s x c ↔ GoodProposal d s y c := by
  have e : d.row x = d.row y := d.row_invariant _ _ hxy
  have hlen := congrArg List.length e
  have same (i : ℕ) (hi : i < (d.row x).length) : rowRead d i x = rowRead d i y :=
    rowRead_eq d hxy hi
  have ht : proposalTail d s x c = proposalTail d s y c := by
    ext z
    change (∀ i < (d.row x).length, _) ↔ (∀ i < (d.row y).length, _)
    rw [← hlen]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
  unfold GoodProposal
  rw [ht,← hlen]
  refine and_congr
    (forall_congr' fun i => forall_congr' fun hi => by rw [same i hi])
    (and_congr_left' (forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => by rw [same i hi,same j hj]))

theorem measurable_bounded_forall {Y : Type*} [MeasurableSpace Y] {n : Y → ℕ}
    (hn : Measurable n) {test : Y → ℕ → Prop}
    (ht : ∀ i, MeasurableSet {p | test p i}) :
    MeasurableSet {p | ∀ i < n p, test p i} := by
  have h : {p | ∀ i < n p, test p i} = ⋂ i, {p | i < n p}ᶜ ∪ {p | test p i} := by
    ext p
    exact (forall_congr' fun i => imp_iff_not_or).trans (by simp)
  rw [h]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const hn).compl.union (ht i)

theorem GoodProposal.measurableSection (d : DJK.PresentedRows G) (s : Stage F K)
    (hK : MeasurableSet K) (c : Proposal) :
    MeasurableSet {p : X × Cantor | p.2 ∈ proposalTail d s p.1 c} := by
  apply measurable_bounded_forall ((rowLength_measurable d).comp measurable_fst)
  intro i
  have hm : Measurable (fun p : X × Cantor => rowRead d i p.1) :=
    (rowRead_measurable d i).comp measurable_fst
  have hw : Measurable (fun p : X × Cantor => s.word (rowRead d i p.1) ++ c.2[i]?.getD []) :=
    (measurable_of_countable (fun w : Word => w ++ c.2[i]?.getD [])).comp (s.measurable_word.comp hm)
  exact (hm.prodMk (Word.fill_measurable.comp (hw.prodMk measurable_snd))) hK

theorem GoodProposal.measurableSet (d : DJK.PresentedRows G) (s : Stage F K)
    (hF : MeasurableSet {p : X × X | F p.1 p.2}) (hK : MeasurableSet K) (c : Proposal) :
    MeasurableSet {x | GoodProposal d s x c} := by
  refine (measurable_bounded_forall (rowLength_measurable d) fun i => ?_).inter
    ((measurable_bounded_forall (rowLength_measurable d) fun i =>
      measurable_bounded_forall (rowLength_measurable d) fun j => ?_).inter ?_)
  · have hm : Measurable (fun x => (s.word (rowRead d i x)).length) :=
      (measurable_of_countable (fun w : Word => w.length)).comp
        (s.measurable_word.comp (rowRead_measurable d i))
    exact (measurableSet_lt hm measurable_const).inter
      (measurableSet_eq_fun (hm.add_const _) measurable_const)
  · by_cases h : c.2[i]?.getD [] = c.2[j]?.getD []
    · simp [h]
    · have hr : MeasurableSet {x | F (rowRead d i x) (rowRead d j x)} :=
        ((rowRead_measurable d i).prodMk (rowRead_measurable d j)) hF
      have he : {p : X | F (rowRead d i p) (rowRead d j p) →
          c.2[i]?.getD [] = c.2[j]?.getD []} =
          {p : X | F (rowRead d i p) (rowRead d j p)}ᶜ := by ext p; simp [h]
      rw [he]
      exact hr.compl
  · have hm := measurable_measure_prodMk_left (ν := fairHaar) (GoodProposal.measurableSection d s hK c)
    exact measurableSet_lt measurable_const hm

theorem GoodProposal.exists_of_residual (d : DJK.PresentedRows G) (e : DJK.PresentedRows F)
    (s : Stage F K) (hK : MeasurableSet K) (x : X) :
    ∃ c : Proposal, GoodProposal d s x c := by
  classical
  let I := Fin (d.row x).length
  let y (i : I) := rowRead d i x
  let A (i : I) := residual F K s.word (y i)
  have hA (i : I) : MeasurableSet (A i) := measurable_prodMk_left
    (residual_measurable e hK s.measurable_word)
  let old (i : I) := (s.word (y i)).length
  obtain ⟨L,a,_,hL,hp⟩ :=
    synchronized_tail_extension A hA (fun i => s.residual_pos (y i)) old 0
  have hfind (i : I) : ∃ j < (d.row x).length, F (y i) (rowRead d j x) :=
    ⟨i,i.isLt,F.refl (y i)⟩
  let r (i : I) : I := ⟨Nat.find (hfind i),(Nat.find_spec (hfind i)).1⟩
  have hr (i : I) : F (y i) (y (r i)) := (Nat.find_spec (hfind i)).2
  have hsame (i j : I) (h : F (y i) (y j)) : r i = r j := by
    apply Fin.ext
    apply le_antisymm
    · exact Nat.find_min' (hfind i) ⟨(r j).isLt,F.trans h (hr j)⟩
    · exact Nat.find_min' (hfind j) ⟨(r i).isLt,F.trans (F.symm h) (hr i)⟩
  let v (i : I) : Word := Word.ofBits (L - old (r i)) (a (r i))
  let Q : List Word := List.ofFn v
  have hRead (i : I) : Q[i.val]?.getD [] = v i := by
    change ((List.ofFn v)[i.val]?).getD [] = v i
    rw [List.getElem?_eq_getElem (by simp [i.isLt]),Option.getD_some,List.getElem_ofFn]
  refine ⟨(L,Q),⟨?_,?_,?_⟩⟩
  · intro i hi
    change old ⟨i,hi⟩ < L ∧ old ⟨i,hi⟩ + (Q[i]?.getD []).length = L
    rw [hRead ⟨i,hi⟩]
    have hEq : old (r ⟨i,hi⟩) = old ⟨i,hi⟩ := (s.length_same (hr ⟨i,hi⟩)).symm
    have hx := hL ⟨i,hi⟩
    exact ⟨hx,by simp only [v,Word.ofBits_length,hEq]; omega⟩
  · intro i hi j hj h
    change Q[i]?.getD [] = Q[j]?.getD []
    rw [hRead ⟨i,hi⟩,hRead ⟨j,hj⟩]
    unfold v
    rw [hsame ⟨i,hi⟩ ⟨j,hj⟩ h]
  · refine hp.trans_le (measure_mono ?_)
    intro z hz i hi
    let ii : I := ⟨i,hi⟩
    have hz' := mem_iInter.mp hz (r ii)
    rw [show ((L,Q) : Proposal).2[i]?.getD [] = v ii from hRead ii]
    rw [Word.fill_append,show (v ii).fill z =
      Chapter4.Eggleston.fillCantorPrefix (L-old (r ii)) (a (r ii)) z from Word.fill_ofBits _ _ _]
    exact hz' _ (F.symm (hr ii))

end
#print axioms GoodProposal.measurableSet
#print axioms GoodProposal.exists_of_residual
end InvariantsUniversality.HyperfiniteFlips
