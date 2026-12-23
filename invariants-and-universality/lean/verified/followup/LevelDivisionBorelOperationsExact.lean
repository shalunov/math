module
public import LevelDivisionBorelCodeExact
public import LevelDivisionTorsionExact
public import Mathlib.Order.PiLex
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
universe u v w

namespace InvariantsUniversality.LevelDivision
open scoped Code BigOperators Classical
open Code IU.Root.Ch17.JointGroups
noncomputable section

scoped instance zmodDiscrete (n : ℕ) : MeasurableSpace (ZMod n) := ⊤
scoped instance zmodDiscreteSpec (n : ℕ) : DiscreteMeasurableSpace (ZMod n) := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)
scoped instance rationalCircleDiscrete : MeasurableSpace RationalCircle := ⊤
scoped instance rationalCircleDiscreteSpec : DiscreteMeasurableSpace RationalCircle := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

scoped instance (n : ℕ) : Countable (ZMod n) := ZMod.intCast_surjective.countable
scoped instance : Countable RationalCircle :=
  (QuotientAddGroup.mk_surjective : Function.Surjective
    (QuotientAddGroup.mk : ℚ → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).countable

abbrev CantorLex := Lex (ℕ → Bool)

scoped instance cantorLexMeasurable : MeasurableSpace CantorLex :=
  MeasurableSpace.comap (fun x : CantorLex => ofLex x) inferInstance

theorem cantorLex_coordinate_measurable (i : ℕ) :
    Measurable (fun x : CantorLex => ofLex x i) :=
  (measurable_pi_apply i).comp (comap_measurable _)

theorem cantorLex_measurable_lt : MeasurableSet {p : CantorLex × CantorLex | p.1 < p.2} := by
  change MeasurableSet {p : CantorLex × CantorLex |
    ∃ i : ℕ, (∀ j : ℕ, j < i → ofLex p.1 j = ofLex p.2 j) ∧
      ofLex p.1 i < ofLex p.2 i}
  refine measurable_exists _ (fun i => ?_)
  change MeasurableSet ({p : CantorLex × CantorLex | ∀ j : ℕ, j < i →
    ofLex p.1 j = ofLex p.2 j} ∩ {p : CantorLex × CantorLex | ofLex p.1 i < ofLex p.2 i})
  refine (measurable_forall _ (fun j => ?_)).inter ?_
  · by_cases h : j < i
    · simpa only [h, true_implies, Function.comp_def] using measurableSet_eq_fun
        ((cantorLex_coordinate_measurable j).comp
          (measurable_fst : Measurable (Prod.fst : CantorLex × CantorLex → CantorLex)))
        ((cantorLex_coordinate_measurable j).comp measurable_snd)
    · simpa only [h, false_implies, Set.ofPred_true] using
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set (CantorLex × CantorLex)))
  · exact (((cantorLex_coordinate_measurable i).comp measurable_fst).prodMk
      ((cantorLex_coordinate_measurable i).comp measurable_snd))
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 < q.2})

theorem measuredModelOfEquiv {A B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (e : A ≃ B) : @StandardBorelSpace A (MeasurableSpace.comap e inferInstance) := by
  let := (upgradeStandardBorel B).toTopologicalSpace
  let : TopologicalSpace A := TopologicalSpace.induced e inferInstance
  let : MeasurableSpace A := MeasurableSpace.comap (e : A → B) ‹MeasurableSpace B›
  let E : A ≃ₜ B := ⟨e, continuous_induced_dom, continuous_induced_rng.mpr (by
    convert continuous_id using 1
    funext y
    exact e.apply_symm_apply y)⟩
  have hp : PolishSpace A := E.isClosedEmbedding.polishSpace
  refine @StandardBorelSpace.mk A (MeasurableSpace.comap (e : A → B) ‹MeasurableSpace B›) ?_
  refine ⟨TopologicalSpace.induced e (upgradeStandardBorel B).toTopologicalSpace, ?_, hp⟩
  apply BorelSpace.mk
  exact (congrArg (MeasurableSpace.comap (e : A → B))
    (eq_borel_upgradeStandardBorel B)).trans borel_comap.symm

scoped instance cantorLexStandardBorel : StandardBorelSpace CantorLex :=
  measuredModelOfEquiv (ofLex : CantorLex ≃ (ℕ → Bool))

theorem codedFinsupp_standardBorel {X C : Type*} [LinearOrder X] [Inhabited X]
    [AddCommMonoid C] [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X]
    [StandardBorelSpace C] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    StandardBorelSpace (X →₀ C) := by
  let : StandardBorelSpace (Canonical X C) := (valid_measurable hX).standardBorel
  exact measuredModelOfEquiv canonicalCode

theorem finsupp_single_measurable {X C : Type*} [LinearOrder X] [Inhabited X] [AddCommMonoid C]
    [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C]
    [Countable C] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (fun p : X × C => Finsupp.single p.1 p.2) := by
  let k (p : X × C) : Raw X C := (1, fun _ => p)
  have hk : Measurable k := measurable_const.prodMk (measurable_pi_iff.mpr (fun _ => measurable_id))
  have he (p : X × C) : pack (k p) = Finsupp.single p.1 p.2 := by
    simp only [k, pack, Fin.sum_univ_one]
  simpa only [Function.comp_def, he] using (pack_measurable hX).comp hk

def mappedRaw {X A B : Type*} (g : A → B) (p : Raw X A) : Raw X B :=
  (p.1, fun i => ((p.2 i).1, g ((p.2 i).2)))

theorem mappedRaw_pack {X A B : Type*} [LinearOrder X] [Inhabited X]
    [AddCommMonoid A] [AddCommMonoid B] (g : A → B) (h₀ : g 0 = 0)
    {p : Raw X A} (hp : Valid p) :
    pack (mappedRaw g p) = Finsupp.mapRange g h₀ (pack p) := by
  ext x
  rw [Finsupp.mapRange_apply]
  by_cases h : ∃ i : Fin p.1, (p.2 i.val).1 = x
  · obtain ⟨i,rfl⟩ := h
    rw [pack_eval_visible hp]
    rw [pack_apply]
    change (∑ j : Fin p.1, if (p.2 j.val).1 = (p.2 i.val).1 then g (p.2 j.val).2 else 0) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun e => hj (hp.1.injective e))
    · simp
  · rw [pack_eval_not_visible h, h₀]
    apply pack_eval_not_visible
    exact h

theorem finsupp_mapRange_measurable {X A B : Type*} [LinearOrder X] [Inhabited X]
    [AddCommMonoid A] [AddCommMonoid B] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace X] [StandardBorelSpace B] [Countable B]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) (g : A → B) (h₀ : g 0 = 0) (hg : Measurable g) :
    Measurable (Finsupp.mapRange g h₀ : (X →₀ A) → X →₀ B) := by
  have h : Measurable (mappedRaw (X := X) g) := measurable_fst.prodMk
    (measurable_pi_iff.mpr (fun i => (rawEntry_measurable i).fst.prodMk
      (hg.comp (rawEntry_measurable i).snd)))
  have hm := (pack_measurable hX).comp (h.comp (measurable_subtype_coe.comp
    (canonicalCode_measurable : Measurable ((canonicalCode : (X →₀ A) ≃ Canonical X A) : _ → _))))
  convert hm using 1
  funext f
  change Finsupp.mapRange g h₀ f = pack (mappedRaw g (canonicalCode f).val)
  rw [mappedRaw_pack g h₀ (canonicalCode f).property, pack_canonicalCode]

theorem reduceResidues_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) {m n : ℕ} (h : m ∣ n) :
    Measurable (reduceResidues X h : Residues X n → Residues X m) :=
  finsupp_mapRange_measurable hX _ (map_zero _) (measurable_of_countable _)

theorem factorialCompatible_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    MeasurableSet (factorialCompatible X : Set (∀ n : ℕ, Residues X (Nat.factorial n))) := by
  have e : (factorialCompatible X : Set (∀ n : ℕ, Residues X (Nat.factorial n))) =
      {x | ∀ n, reduceResidues X (Nat.factorial_dvd_factorial (Nat.le_succ n)) (x (n+1)) = x n} := by
    ext x
    exact factorialCompatible_iff_consecutive x
  rw [e]
  refine measurable_forall _ (fun n => ?_)
  let : StandardBorelSpace (Residues X (Nat.factorial n)) := codedFinsupp_standardBorel hX
  exact measurableSet_eq_fun
    ((reduceResidues_measurable hX (Nat.factorial_dvd_factorial (Nat.le_succ n))).comp
      (measurable_pi_apply (n+1))) (measurable_pi_apply n)

theorem factorialCompletion_standardBorel {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    StandardBorelSpace (FactorialCompletion X) := by
  let H (n : ℕ) : StandardBorelSpace (Residues X (Nat.factorial n)) := codedFinsupp_standardBorel hX
  exact (factorialCompatible_measurable hX).standardBorel

theorem completionBasis_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (completionBasis : X → FactorialCompletion X) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro n
  have he (x : X) : (completionBasis x).val n = Finsupp.single x 1 := by
    change integerResidues X (Nat.factorial n) (Finsupp.single x 1) = _
    rw [integerResidues, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    simp
  change Measurable (fun x : X => (completionBasis x).val n)
  simp_rw [he]
  exact (finsupp_single_measurable hX (C := ZMod (Nat.factorial n))).comp
    (measurable_id.prodMk (measurable_const (a := (1 : ZMod (Nat.factorial n)))))

theorem reduce_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) (m : ℕ) (hm : 0 < m) :
    Measurable (reduce X m hm : FactorialCompletion X → Residues X m) :=
  (reduceResidues_measurable hX (Nat.dvd_factorial hm le_rfl)).comp
    ((measurable_pi_apply m).comp measurable_subtype_coe)

theorem coordinateRoot_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) (d : ℕ) :
    Measurable (coordinateRoot d : TorsionValues X → TorsionValues X) := by
  exact finsupp_mapRange_measurable hX _ (circleRoot_zero d) (measurable_of_countable _)

end
end InvariantsUniversality.LevelDivision
#print axioms InvariantsUniversality.LevelDivision.factorialCompletion_standardBorel
#print axioms InvariantsUniversality.LevelDivision.coordinateRoot_measurable
