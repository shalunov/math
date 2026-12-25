import Fibres
import Reverse
import Manthe.Cone
import RangeStatement

open Set Function MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

/-- For a reduction of Turing equality to itself the saturation of the
range is Borel. Each vertical section is empty or one whole degree. -/
private theorem saturation (f : Tape → Tape) (mf : Measurable f)
    (hf : ∀ x y, actualTapeDegreeSame x y ↔ actualTapeDegreeSame (f x) (f y)) :
    MeasurableSet {y | ∃ x, actualTapeDegreeSame y (f x)} ∧
    ∀ y, {x | f x = y}.Countable := by
  let P : Set (Tape × Tape) := {p | actualTapeDegreeSame p.1 (f p.2)}
  have me : MeasurableSet P := originalRaw_actualTapeDegreeSame_borel.preimage
    (measurable_fst.prodMk (mf.comp measurable_snd))
  have E := originalRaw_actualTapeDegreeSame_equivalence
  have hsec (y : Tape) : {x | (y,x) ∈ P}.Countable := by
    by_cases h : ∃ z, (y,z) ∈ P
    · obtain ⟨z,hz⟩ := h
      apply (originalRaw_actualTapeDegreeSame_countable z).mono
      intro x hx
      exact (hf x z).mpr (E.trans (E.symm hx) hz)
    · exact Set.countable_empty.mono fun x hx => (h ⟨x,hx⟩).elim
  obtain ⟨G,meG,hi,_,hG⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections me hsec
  constructor
  · have h : {y | ∃ x, actualTapeDegreeSame y (f x)} = Prod.fst '' P :=
      Set.ext fun y => (edge_fst_member (D := P) (x := y)).symm
    rw [h,← hG,Set.image_iUnion]
    exact MeasurableSet.iUnion fun n => (meG n).image_of_measurable_injOn measurable_fst (hi n)
  · intro y
    apply (hsec y).mono
    intro x hx
    change f x = y at hx
    exact show actualTapeDegreeSame y (f x) from hx ▸ E.refl (f x)

/-- Two disjoint copies of Turing equivalence inside the universal shift.
This use of the presentation theorem is independent of the arithmetic map. -/
private theorem twoCopies :
    ∃ g : Tape × Bool → FreeTwoNames, Measurable g ∧ ∀ p q,
      (actualTapeDegreeSame p.1 q.1 ∧ p.2 = q.2) ↔ freeTwoShiftOrbit (g p) (g q) := by
  let R (p q : Tape × Bool) := actualTapeDegreeSame p.1 q.1 ∧ p.2 = q.2
  have E := originalRaw_actualTapeDegreeSame_equivalence
  have he : Equivalence R :=
    ⟨fun p => ⟨E.refl p.1,rfl⟩,fun h => ⟨E.symm h.1,h.2.symm⟩,
     fun h k => ⟨E.trans h.1 k.1,h.2.trans k.2⟩⟩
  have hB : MeasurableSet {p : (Tape × Bool) × Tape × Bool | R p.1 p.2} :=
    (originalRaw_actualTapeDegreeSame_borel.preimage
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
  have hC (q : Tape × Bool) : {p | R p q}.Countable := by
    apply ((originalRaw_actualTapeDegreeSame_countable q.1).prod
      (Set.countable_univ (α := Bool))).mono
    intro p hp
    exact And.intro hp.1 (Set.mem_univ p.2)
  let code (p : Tape × Bool) : Tape := fun n => if n = 0 then p.2 else p.1 (n-1)
  have mc : Measurable code := by
    apply measurable_pi_iff.mpr
    rintro (_|n)
    · exact measurable_snd
    · exact (measurable_pi_apply n).comp measurable_fst
  have ic : Injective code := fun p q h =>
    Prod.ext (funext fun n => congrFun h (n+1)) (congrFun h 0)
  exact actualCBER_to_binary_F2_from_literal_LN R he hB hC code mc ic


/-- A single dichotomy separates the two disjoint cofinal ranges. -/
theorem actualFreeTwo_not_reducible_to_nativeTuring_from_rangeCofinality
    (cofinal : actualSteiferRangeCofinality) (det : BorelBinaryDeterminacy) :
    ¬ ∃ r : FreeTwoNames → Tape, Measurable r ∧
      ∀ x y, freeTwoShiftOrbit x y ↔ actualTapeDegreeSame (r x) (r y) := by
  rintro ⟨r,mr,hr⟩
  obtain ⟨g,mg,hg⟩ := twoCopies
  let f (b : Bool) (x : Tape) := r (g (x,b))
  have mf (b : Bool) : Measurable (f b) :=
    mr.comp (mg.comp (measurable_id.prodMk measurable_const))
  have red (b c : Bool) (x y : Tape) :
      (actualTapeDegreeSame x y ∧ b = c) ↔ actualTapeDegreeSame (f b x) (f c y) :=
    (hg (x,b) (y,c)).trans (hr _ _)
  have same (b : Bool) (x y : Tape) :
      actualTapeDegreeSame x y ↔ actualTapeDegreeSame (f b x) (f b y) :=
    ⟨fun h => (red b b x y).mp ⟨h,rfl⟩, fun h => ((red b b x y).mpr h).1⟩
  have hit (b : Bool) := cofinal (f b) (mf b) (saturation _ (mf b) (same b)).2
    (fun x y => (same b x y).mp)
  let U : Set Tape := {y | ∃ x, actualTapeDegreeSame y (f false x)}
  have E := originalRaw_actualTapeDegreeSame_equivalence
  have inv (x y : Tape) (h : actualTapeDegreeSame x y) : x ∈ U ↔ y ∈ U := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,E.trans (E.symm h) hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,E.trans h hz⟩
  rcases native_borel_cone_dichotomy_of_borel_binary_determinacy det U
      (saturation _ (mf false) (same false)).1 inv with ⟨s,h⟩ | ⟨s,h⟩
  · obtain ⟨x,hx⟩ := hit true s
    obtain ⟨y,hy⟩ := h _ hx
    exact Bool.noConfusion ((red true false x y).mpr hy).2
  · obtain ⟨x,hx⟩ := hit false s
    exact h _ hx ⟨x,E.refl _⟩

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.actualFreeTwo_not_reducible_to_nativeTuring_from_rangeCofinality
