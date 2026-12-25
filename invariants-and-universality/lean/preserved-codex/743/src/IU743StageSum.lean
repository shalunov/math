import IUPrimeChainBoundedCofinalSources493

/-! The countable sum Bα in prime.tex, lines 188–196.
The source tag has the full public Uα tape. For each predecessor tag
the two unused coordinates are fixed, leaving exactly one Cantor tape. -/

open Set Function MeasureTheory MeasurableSpace Ordinal
open InvariantsUniversality.PrimeChain
open scoped Classical

namespace InvariantsUniversality.PrimeExtension

noncomputable section

/-- The extra tag is the source, including at the initial stage. -/
def StageTag (a : CountableRank) := Option (Iio a.val)

instance (a : CountableRank) : Countable (StageTag a) := by
  let : Countable (Iio a.val) :=
    (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  unfold StageTag
  infer_instance

instance (a : CountableRank) : MeasurableSpace (StageTag a) := ⊤

instance (a : CountableRank) : DiscreteMeasurableSpace (StageTag a) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def sourceTag (a : CountableRank) : StageTag a := (none : Option (Iio a.val))
private def earlierTag {a : CountableRank} (b : Iio a.val) : StageTag a := some b

private def stageDomain (a : CountableRank) : Set (StageTag a × PrimeSourceTape) :=
  {p | p.1 = sourceTag a ∨ p.2.1 = 0 ∧ p.2.2.1 = (fun _ => false)}

/-- Tagged disjoint union of the public source and all earlier Cantor tapes. -/
abbrev StageTape (a : CountableRank) := ↥(stageDomain a)

instance (a : CountableRank) : StandardBorelSpace (StageTape a) := by
  have h : MeasurableSet (stageDomain a) :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd))
          measurable_const))
  exact h.standardBorel

private def stagePart (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) (i : StageTag a) : PrimeSourceTape → PrimeSourceTape → Prop :=
  match (show Option (Iio a.val) from i) with
  | none => boundedSourceCodeRelation L a
  | some b => fun x y => (D b).Rel x.2.2 y.2.2

/-- Different summands are incomparable. -/
def stageSum (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) (x y : StageTape a) : Prop :=
  x.val.1 = y.val.1 ∧ stagePart L a D x.val.1 x.val.2 y.val.2

theorem stageSum_equiv (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) : Equivalence (stageSum L a D) := by
  have e (i : StageTag a) : Equivalence (stagePart L a D i) := by
    change Option (Iio a.val) at i
    cases i with
    | none => exact boundedSourceCodeRelation_equiv L a
    | some b =>
      exact ⟨fun x => (D b).rel_refl x.2.2, fun h => (D b).rel_symm h,
        fun h k => (D b).rel_trans h k⟩
  refine ⟨fun x => ⟨rfl,(e _).refl _⟩,?_,?_⟩
  · rintro x y ⟨hi,h⟩
    refine ⟨hi.symm,?_⟩
    rw [←hi]
    exact (e _).symm h
  · rintro x y z ⟨hi,h⟩ ⟨hj,k⟩
    rw [←hi] at k
    exact ⟨hi.trans hj,(e _).trans h k⟩

theorem stageSum_borel (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) (hd : ∀ b, (D b).Borel) :
    MeasurableSet {p : StageTape a × StageTape a | stageSum L a D p.1 p.2} := by
  have m (i : StageTag a) :
      MeasurableSet {p : PrimeSourceTape × PrimeSourceTape | stagePart L a D i p.1 p.2} := by
    change Option (Iio a.val) at i
    cases i with
    | none => exact boundedSourceCodeRelation_borel L a
    | some b =>
      have h : Measurable (fun x : PrimeSourceTape => x.2.2) :=
        measurable_snd.comp measurable_snd
      exact ((D b).diff_code_borel (hd b)).preimage (h.prodMap h)
  let P := StageTape a × StageTape a
  let i (x : StageTape a) := x.val.1
  let f (x : StageTape a) := x.val.2
  have mi : Measurable i := measurable_fst.comp measurable_subtype_coe
  have mf : Measurable f := measurable_snd.comp measurable_subtype_coe
  let T (t : StageTag a) := {p : P | i p.1 = t ∧ i p.2 = t ∧ stagePart L a D t (f p.1) (f p.2)}
  have hT (t : StageTag a) : MeasurableSet (T t) :=
    (measurableSet_eq_fun (mi.comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun (mi.comp measurable_snd) measurable_const).inter
        ((m t).preimage (mf.prodMap mf)))
  convert MeasurableSet.iUnion hT using 1
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨i p.1,rfl,h.symm,k⟩
  · rintro ⟨t,h,g,k⟩
    refine ⟨h.trans g.symm,?_⟩
    change stagePart L a D (i p.1) (f p.1) (f p.2)
    rw [h]
    exact k

theorem stageSum_predecessor (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) (b : Iio a.val) :
    ∃ f : Cantor → StageTape a, Measurable f ∧
      ∀ x y, (D b).Rel x y ↔ stageSum L a D (f x) (f y) := by
  let f (x : Cantor) : StageTape a :=
    ⟨(earlierTag (a := a) b,0,(fun _ => false),x), Or.inr ⟨rfl,rfl⟩⟩
  have mf : Measurable f := (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).subtype_mk
  exact ⟨f,mf,fun _ _ => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩⟩

theorem stageSum_source (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (D : Iio a.val → BitIdeal ℕ) :
    ∃ f : PrimeSourceTape → StageTape a, Measurable f ∧
      ∀ x y, boundedSourceCodeRelation L a x y ↔ stageSum L a D (f x) (f y) := by
  let f (x : PrimeSourceTape) : StageTape a := ⟨(sourceTag a,x),Or.inl rfl⟩
  have mf : Measurable f := (measurable_const.prodMk measurable_id).subtype_mk
  exact ⟨f,mf,fun _ _ => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩⟩

end

#print axioms stageSum_equiv
#print axioms stageSum_borel
#print axioms stageSum_predecessor
#print axioms stageSum_source

end InvariantsUniversality.PrimeExtension
