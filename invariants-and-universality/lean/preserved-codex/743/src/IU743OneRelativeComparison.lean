import IUPrintedDiffuse743NativePrimeControls

/-! Canonical-Equivalences.tex 462–475, 486–493. For one fixed pair
of Borel readings, stabilize all tuple comparisons with one countable
bank. The rank and the Borel comparison work in both readings. -/

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable {M N : CantorPair → StructureTape}

def relativeTupleTest (M N : CantorPair → StructureTape) (t : TuplePair)
    (a : CountableRank) : Set CantorPair :=
  {p | backForth a.val (M p) t.2.1 (N p) t.2.2}

theorem relativeTupleTest_borel (m : Measurable M) (n : Measurable N)
    (t : TuplePair) (a : CountableRank) : MeasurableSet (relativeTupleTest M N t a) :=
  (backForth_borel a.val a.property t.2.1 t.2.2).preimage (m.prodMk n)

/-- The same countable rank stabilizes all tuple pairs modulo both
ideals. No isomorphism relation is used as a measurable event. -/
theorem one_relative_stable_rank (m : Measurable M) (n : Measurable N) :
    ∃ a : CountableRank, ∃ S : Set CantorPair, MeasurableSet S ∧
      S ∈ ae fairPair ∧ S ∈ residual CantorPair ∧
      ∀ p ∈ S, structureTupleStable a (M p) (N p) := by
  obtain ⟨C,hcnt,h0,hC⟩ := exists_countable_basis CantorPair
  let : Countable C := hcnt.to_subtype
  let T := relativeTupleTest M N
  have anti (t : TuplePair) : Antitone (T t) :=
    fun _ _ le _ h => backForth_mono h le
  let value (i : TuplePair × Option C) (a : CountableRank) : ℝ :=
    match i.2 with
    | none => fairPair.real (T i.1 a)
    | some U => if ¬IsMeagre (T i.1 a ∩ U.val) then 1 else 0
  have mono (i : TuplePair × Option C) : Antitone (value i) := by
    rintro a b le
    rcases i with ⟨t,_ | U⟩
    · exact measureReal_mono (anti t le)
    · have imp : ¬IsMeagre (T t b ∩ U.val) → ¬IsMeagre (T t a ∩ U.val) :=
        fun hb ha => hb (ha.mono (inter_subset_inter_left U.val (anti t le)))
      by_cases hb : ¬IsMeagre (T t b ∩ U.val)
      · simp only [value,ite_eq_left hb,ite_eq_left (imp hb),le_refl]
      · by_cases ha : ¬IsMeagre (T t a ∩ U.val)
        · simp only [value,ite_eq_right hb,ite_eq_left ha,zero_le_one]
        · simp only [value,ite_eq_right hb,ite_eq_right ha,le_refl]
  obtain ⟨a,h⟩ := real_bank_has_countable_stable_step value mono
  let D (t : TuplePair) := T t a \ T t (nextCountableRank a)
  have measurableT := relativeTupleTest_borel m n
  have md (t : TuplePair) : MeasurableSet (D t) :=
    (measurableT t a).diff (measurableT t _)
  have sub (t : TuplePair) : T t (nextCountableRank a) ⊆ T t a :=
    anti t (Order.le_succ a.val)
  have null (t : TuplePair) : (D t)ᶜ ∈ ae fairPair := by
    have eq : fairPair.real (T t a) = fairPair.real (T t (nextCountableRank a)) :=
      h (t,none)
    have zero : fairPair.real (D t) = 0 :=
      (measureReal_sdiff (μ := fairPair) (sub t) (measurableT t _)).trans (sub_eq_zero.mpr eq)
    rw [mem_ae_iff,compl_compl]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero
  have small (t : TuplePair) : (D t)ᶜ ∈ residual CantorPair := by
    suffices hm : IsMeagre (D t) from hm
    refine bp_same_basis_profile (sub t) (measurableT t _).baireMeasurableSet
      (measurableT t _).baireMeasurableSet hC h0 ?_
    intro U
    have eq : (if ¬IsMeagre (T t a ∩ U.val) then (1:ℝ) else 0) =
        (if ¬IsMeagre (T t (nextCountableRank a) ∩ U.val) then (1:ℝ) else 0) :=
      h (t,some U)
    by_cases ha : ¬IsMeagre (T t a ∩ U.val) <;>
      by_cases hb : ¬IsMeagre (T t (nextCountableRank a) ∩ U.val) 
    · exact iff_of_true ha hb
    · simp [ha,hb] at eq
    · simp [ha,hb] at eq
    · exact iff_of_false ha hb
  refine ⟨a,⋂ t, (D t)ᶜ, MeasurableSet.iInter fun t => (md t).compl,
    countable_iInter_mem.mpr null, countable_iInter_mem.mpr small, ?_⟩
  intro p hp k u v h0
  by_contra hn
  exact (mem_iInter.mp hp ⟨k,u,v⟩) ⟨h0,hn⟩

theorem one_relative_comparison (m : Measurable M) (n : Measurable N) :
    ∃ a : CountableRank, ∃ S : Set CantorPair, MeasurableSet S ∧
      S ∈ ae fairPair ∧ S ∈ residual CantorPair ∧
      ∀ p ∈ S, ∀ b : CountableRank, a ≤ b →
        (backForth b.val (M p) (Fin.elim0 : NatTuple 0) (N p) (Fin.elim0 : NatTuple 0)
          ↔ structureIso (M p) (N p)) := by
  obtain ⟨a,S,mS,hμ,hc,h⟩ := one_relative_stable_rank m n
  refine ⟨a,S,mS,hμ,hc,?_⟩
  intro p hp b hab
  constructor
  · intro e
    exact structureIso_of_stable_emptyBackForth (h p hp) (backForth_mono e hab)
  · rintro ⟨e,he⟩
    have he0 : e ∘ (Fin.elim0 : NatTuple 0) = Fin.elim0 := funext fun i => Fin.elim0 i
    simpa only [he0] using backForth_iso b.val e he (Fin.elim0 : NatTuple 0)

/-- Fix the row mask before choosing the comparison. -/
theorem fixed_row_resampling_comparison {f : Cantor → StructureTape}
    (hf : Measurable f) (mask : Cantor) :
    ∃ a : CountableRank, ∃ S : Set CantorPair, MeasurableSet S ∧
      S ∈ ae fairPair ∧ S ∈ residual CantorPair ∧
      ∀ p ∈ S, ∀ b : CountableRank, a ≤ b →
        (backForth b.val (f p.2) (Fin.elim0 : NatTuple 0)
          (f (rawRowSplice mask p.1 p.2)) (Fin.elim0 : NatTuple 0) ↔
            structureIso (f p.2) (f (rawRowSplice mask p.1 p.2))) := by
  have ms : Measurable (fun p : CantorPair => rawRowSplice mask p.1 p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : mask (jpRow i) = true
    · simpa only [rawRowSplice, hi, ite_true] using! (measurable_pi_apply i).comp
        (measurable_fst : Measurable (@Prod.fst Cantor Cantor))
    · simpa only [rawRowSplice, ite_eq_right hi] using! (measurable_pi_apply i).comp
        (measurable_snd : Measurable (@Prod.snd Cantor Cantor))
  exact one_relative_comparison (hf.comp measurable_snd) (hf.comp ms)

end

#print axioms one_relative_stable_rank
#print axioms one_relative_comparison
#print axioms fixed_row_resampling_comparison

end InvariantsUniversality.PrimeExtension
