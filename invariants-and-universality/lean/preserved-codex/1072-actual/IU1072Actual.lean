import IU1071Corrected
import IU1072Payload

/-!
# §10.7.2  Recovering the fixed input

The two evaluators have different conventions for a missing delimiter.
Every child of a genuine tagged tape is again a genuine tagged tape, so
agreement on those tapes suffices at every depth.
-/

namespace IU1072Actual

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open IU1071Corrected IU1072Payload

/-- The same table entry produces the same tagged child on both sides.
The total readouts have domain `univ`, including after an erroneous instruction. -/
theorem common_tagged_child (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n)
    (d : Bool) (u : ℕ) (x : Cantor) (s : Fin 64) :
    ∃ (b : Bool) (v : ℕ) (z : Cantor),
      borelChild (fun _ => univ) (fun j p => θ j p.val) T (taggedPhysicalRecord d u x) s =
        taggedPhysicalRecord b v z ∧
      tableChild θ T s (taggedPhysicalRecord d u x) = taggedPhysicalRecord b v z := by
  let a := T (fun i => taggedPhysicalRecord d u x i.val) s
  refine ⟨a.2.1, a.2.2, θ a.1 x, ?_, tableChild_tagged θ T s d u x⟩
  exact borelChild_eq (fun _ => univ) (fun j p => θ j p.val) T
    d a.2.1 u a.2.2 x s a.1 rfl (mem_univ x)

/-- Compare two genuine roots simultaneously. Both depth-zero queries use
the leading XOR, and both successor queries take the same 33-vote decision. -/
theorem tagged_query_eq (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : PrefixTable n)
    (m : ℕ) (d e : Bool) (u v : ℕ) (x y : Cantor) :
    totalDecode θ T (taggedPhysicalRecord d u x, taggedPhysicalRecord e v y) m =
      tableEvaluator θ T (taggedPhysicalRecord d u x) (taggedPhysicalRecord e v y) m := by
  change borelQuery (fun _ => univ) (fun j p => θ j p.val) T m
      (taggedPhysicalRecord d u x, taggedPhysicalRecord e v y) =
    tableQuery θ T m (taggedPhysicalRecord d u x) (taggedPhysicalRecord e v y)
  induction m generalizing d e u v x y with
  | zero => rfl
  | succ m ih =>
    simp only [borelQuery, tableQuery]
    apply congrArg borelVote
    funext s
    obtain ⟨b, r, z, hz, hz'⟩ := common_tagged_child θ T d u x s
    obtain ⟨c, t, w, hw, hw'⟩ := common_tagged_child θ T e v y s
    rw [hz, hw, hz', hw']
    exact ih b c r t z w

/-- Specialize the total Borel clause of §10.7.1 to one record. Keep the
original carrier, the one table chosen before the mask and the very same
exceptional set for each mask. -/
theorem actual_printedFiniteReadout : IU1072Payload.PrintedFiniteReadout := by
  intro θ mθ R mR G mG hG hfib hchild
  let y : Cantor × Fin 1 → Cantor := fun p => R p.1
  have my : Measurable (fun p : {p : Cantor × Fin 1 // p.1 ∈ G} => y p.val) :=
    mR.comp (measurable_fst.comp measurable_subtype_coe)
  have count (q : Cantor) : {p : Cantor × Fin 1 | p.1 ∈ G ∧ y p = q}.Countable := by
    apply Set.Countable.mono _ ((hfib q).image (fun w => (w, (0 : Fin 1))))
    rintro ⟨w, i⟩ hw
    exact ⟨w, hw, Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨tag, mtag, inj, total, _⟩ := printed_finite_readout_10_7_1
    (k := 1) Nat.zero_lt_one physicalArithmeticAddress physicalLetterDigits.symm G mG hG y my count
  let τ := fun w : Cantor => tag (w, 0)
  refine ⟨τ, mtag.comp (measurable_id.prodMk measurable_const), ?_, ?_⟩
  · intro w hw z hz he
    exact congrArg Prod.fst (@inj (w, 0) hw (z, 0) hz he)
  have transitions : ∀ᵐ w ∂fairHaar, ∀ (i : Fin 1) (s : Fin 64),
      ∃ (j : ℕ) (a : Fin 1), θ j (y (w, i)) =
        y (physicalFreeGroupChild physicalArithmeticAddress (physicalLetterDigits.symm s) w, a) := by
    filter_upwards [ae_all_iff.mpr hchild] with w hw
    intro _ s
    obtain ⟨j, hj⟩ := hw s
    exact ⟨j, 0, hj⟩
  intro δ hd hδ
  have hsmall : ENNReal.ofReal δ < 1 / 32 := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 32)).mpr hδ
    rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  obtain ⟨n, T, _, recovers⟩ := total θ mθ transitions (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hd) hsmall
  refine ⟨n, T, ?_⟩
  intro c
  obtain ⟨B, mB, hB, good⟩ := recovers c
  refine ⟨B, mB, hB, ?_⟩
  intro w hw m
  let z := physicalRosterMask physicalArithmeticAddress c w
  exact (tagged_query_eq θ T m (rootLead w) (rootLead z) (τ w) (τ z) (R w) (R z)).symm.trans
    ((good w hw).2.2 0 0 m)

/-- The full printed recovery statement for every countable Borel equivalence relation. -/
theorem printed_payload_10_7_2 : IU1072Payload.Payload1072 :=
  IU1072Payload.payload1072_of_readout actual_printedFiniteReadout

/-- The same conclusion holds for every prescribed measurable class enumeration
containing the identity, with the bank defined by that enumeration. -/
theorem printed_payload_prescribed {Y : Set Cantor} (mY : MeasurableSet Y)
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
        ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b :=
  printed_payload_prescribed_of_readout mY actual_printedFiniteReadout F hF θ hθ

end IU1072Actual

#check IU1072Actual.actual_printedFiniteReadout
#check IU1072Actual.printed_payload_10_7_2
#check IU1072Actual.printed_payload_prescribed
#print axioms IU1072Actual.common_tagged_child
#print axioms IU1072Actual.tagged_query_eq
#print axioms IU1072Actual.actual_printedFiniteReadout
#print axioms IU1072Actual.printed_payload_10_7_2
#print axioms IU1072Actual.printed_payload_prescribed
