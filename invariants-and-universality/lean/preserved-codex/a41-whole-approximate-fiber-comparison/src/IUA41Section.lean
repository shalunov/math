import IUA41Encoding
import IUA41List

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (boolXor)
attribute [local instance] boolXor
namespace IUA41


namespace TapeAction
open Shear

theorem held_cont (a : Cantor) : Continuous (held a) :=
  cont_pair continuous_const (cont_pair continuous_fst continuous_snd)

theorem masked_cont (e : Addresses) (a : Cantor) : Continuous (masked e a) := by
  unfold masked
  simp_rw [mask_eq]
  exact (continuous_fst.add ((row_cont e).comp ((held_cont a).comp continuous_snd))).prodMk
    continuous_snd

theorem degree_words {e : Addresses} {a : Cantor}
    (h : Six (inputs e) (param e a) (preservesY a)) :
    Words (inputs e) (param e a) (preservesY a) :=
  ⟨fun {_ _} hf hg x => (hg _).trans (hf x), unit e, h.ha,h.hb,h.hc⟩

/-- Conditional application of the changed-list lemma. Fubini is used
on the assertion about all common entries. The chosen tables need not
depend measurably on the held coordinates. -/
theorem section_overlap {k : ℕ} (e : Addresses) (a : Cantor)
    (L : Triple → Fin k → Cantor) (mL : ∀ i, Measurable (fun v => L v i))
    (thin : ∀ q, ∃ U : Set Triple, U.Countable ∧ ∀ v i, L v i = q → v ∈ U)
    (hc : ∀ s, ∀ᵐ v ∂tripleHaar, ∀ i, ∃ j,
      ActualTuringLe (L (first (physicalFreeGroupChild e s) v) j) (L v i)) :
    ∀ᵐ v ∂tripleHaar, ∀ i j, actualDegree (L v i) = actualDegree (L (masked e a v) j) →
      ActualTuringLe (held a v.2) (L v i) := by
  let P (v : Triple) := ∀ i j, actualDegree (L v i) = actualDegree (L (masked e a v) j) →
      ActualTuringLe (held a v.2) (L v i)
  have mP : MeasurableSet {v | P v} := by
    unfold P
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (degree_borel (mL i) ((mL j).comp (masked_cont e a).measurable)).imp
        (reduce_borel ((held_cont a).measurable.comp measurable_snd) (mL i))
  have h : ∀ᵐ v ∂tripleHaar, ∀ s i, ∃ j,
      ActualTuringLe (L (first (physicalFreeGroupChild e s) v) j) (L v i) :=
    ae_all_iff.mpr hc
  have hs : ∀ᵐ w ∂pairHaar.prod fairHaar, P (Prod.swap w) := by
    apply (Measure.ae_prod_iff_ae_ae (mP.preimage measurable_swap)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)]
      with u hu
    let y := fun p : Cantor × Fin k => L (p.1,u) p.2
    have hy : Measurable y := measurable_from_prod_countable_left fun i =>
      (mL i).comp (measurable_id.prodMk measurable_const)
    refine common_entry e (held a u) univ MeasurableSet.univ (by simp) y
      (hy.comp measurable_subtype_coe) ?_ ?_
    · intro q
      obtain ⟨U,hU,H⟩ := thin q
      have inj : Function.Injective (fun x : Cantor => (x,u)) :=
        fun _ _ eq => congrArg Prod.fst eq
      apply ((hU.preimage inj).prod (countable_univ (α := Fin k))).mono
      exact fun p hp => ⟨H _ _ hp.2,mem_univ _⟩
    · exact hu.mono fun _ hw i s => hw s i
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs

theorem cut_overlap {G : Grid Triple Degree} (N : G.Names) (S : G.Cut)
    {e : Addresses} {a : Cantor} (h : Six (inputs e) (param e a) (preservesY a))
    (hc : ∀ s, ∀ᵐ v ∂tripleHaar, S.twin v (first (physicalFreeGroupChild e s) v)) :
    ∀ᵐ v ∂tripleHaar, (S.slots v).Finite → S.twin v (masked e a v) →
      ∀ i ∈ S.slots v, ActualTuringLe (held a v.2) (N.rep v i) := by
  have lists (k : ℕ) := section_overlap e a (N.output S (Y a) k)
    (N.test S (Y a) (continuous_Y a).measurable)
    (fun q => by
      obtain ⟨U,hU,H⟩ := N.occur S _ (injective_Y a) q
      exact ⟨U,hU,H k⟩)
    (fun s => (hc s).mono fun v hv => N.child S (Y a) hv (child (degree_words h) s v))
  filter_upwards [ae_all_iff.mpr lists] with v hv
  intro hs hm i hi
  obtain ⟨k,hk⟩ := S.finite_fits hs
  obtain ⟨t,ht,eq⟩ := hm.1 i hi
  obtain ⟨p,hp⟩ := N.covers S (Y a) hk hi
  obtain ⟨q,hq⟩ := N.covers S (Y a) (S.fits_transfer hm hk) ht
  have read := hv k p q
  rw [hp,hq] at read
  exact read (by rw [N.degree _ _ (S.valid _ _ hi),N.degree _ _ (S.valid _ _ ht),eq])

end TapeAction
end IUA41
