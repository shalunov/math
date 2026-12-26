import IUYuStatements

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.YuFirstOracle (D b first_oracle_program)

namespace InvariantsUniversality.Chapter8.YuRawCone8114
universe u

private theorem standardLift (T : Type) [MeasurableSpace T] [StandardBorelSpace T] :
    StandardBorelSpace (ULift.{u} T) := by
  obtain ⟨τ, h₁, h₂⟩ := StandardBorelSpace.polish (α := T)
  let _ : PolishSpace (ULift.{u} T) :=
    (Homeomorph.ulift : ULift.{u} T ≃ₜ T).isClosedEmbedding.polishSpace
  infer_instance

/-- Use the same tapes at every universe level of the selection statement. -/
theorem U_implies_Y (hu : U.{u}) : Y := by
  let _ : StandardBorelSpace (ULift.{u} Tape) := standardLift Tape
  let d : ULift.{u} Tape ≃ᵐ Tape := MeasurableEquiv.ulift
  let E (x y : ULift.{u} Tape) := actualTapeDegreeSame (d x) (d y)
  have eqv := actualTapeDegreeSame_equivalence
  have he : Equivalence E :=
    ⟨fun x => eqv.refl (d x), fun h => eqv.symm h, fun h k => eqv.trans h k⟩
  have hm : MeasurableSet {p : ULift.{u} Tape × ULift.{u} Tape | E p.1 p.2} :=
    actualTapeDegreeSame_borel.preimage
      ((d.measurable.comp measurable_fst).prodMk (d.measurable.comp measurable_snd))
  have hc (x) : {y | E x y}.Countable :=
    (actualTapeDegreeSame_countable (d x)).preimage d.injective
  let P := {p : ULift.{u} Tape × Tape | MartinLofRelative (d p.1) p.2}
  have hp : MeasurableSet P := tape_test_law.1.preimage
    ((d.measurable.comp measurable_fst).prodMk measurable_snd)
  have hpos (x) : 0 < fairHaar (Prod.mk x ⁻¹' P) := by
    have h1 : fairHaar (Prod.mk x ⁻¹' P) = 1 :=
      (prob_compl_eq_zero_iff (hp.preimage (measurable_const.prodMk measurable_id))).mp
        (ae_iff.mp (tape_test_law.2 (d x)))
    rw [h1]
    exact zero_lt_one
  obtain ⟨v, hv, hmem, hd⟩ := hu _ E he hm hc P hp hpos
  refine ⟨v ∘ d.symm, hv.comp d.symm.measurable, fun x y h => ?_, fun x => ?_⟩
  · apply hd
    simpa only [E, d.apply_symm_apply] using h
  · simpa only [P, mem_ofPred_eq, d.apply_symm_apply, Function.comp_apply] using hmem (d.symm x)

/-- Apply the checked least-program result on its entire domain. -/
theorem first_program_total (h : Tape → Tape) (hm : Measurable h)
    (hi : ∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (h x) (h y))
    (hex : ∀ x, ∃ y, actualTapeDegreeSame (h x) y ∧ MartinLofRelative x y) : Y := by
  obtain ⟨_, _, _, hfull, k, _, hs, hout, hdeg⟩ :=
    first_oracle_program id h measurable_id hm
  let liftX : Tape → D id h := fun x => ⟨x, by rw [hfull hex]; exact mem_univ _⟩
  have hmX : Measurable liftX := measurable_id.subtype_mk
  exact ⟨fun x => b h (k (liftX x)) x, hout.comp hmX,
    fun x y hxy => hdeg actualTapeDegreeSame hi (liftX x) (liftX y) hxy,
    fun x => (hs (liftX x)).1.2.2.2⟩

end InvariantsUniversality.Chapter8.YuRawCone8114
