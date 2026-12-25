module
public import IU1183WeakStar
public import Mathlib.Probability.ProductMeasure
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

open Set MeasureTheory Function Filter Topology
open scoped ENNReal Cardinal symmDiff
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
attribute [local instance] stoneBorel stoneBorelSpace

universe u
variable {I : Type u}

/-- The raw algebra of finite-coordinate cylinders of a Boolean cube. -/
def coinAlgebra (I : Type u) : ConcreteSetAlgebra (I → Bool) where
  events := measurableCylinders (fun _ : I => Bool)
  empty_mem := empty_mem_measurableCylinders _
  compl_mem := fun _ h => compl_mem_measurableCylinders h
  union_mem := fun _ _ h k => union_mem_measurableCylinders h k

def coinBit : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance coinBit_prob : IsProbabilityMeasure coinBit where
  measure_univ := by
    simp only [coinBit, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, ENNReal.add_halves]

private theorem coinBit_singleton (a : Bool) : coinBit {a} = 1 / 2 := by
  cases a <;> simp [coinBit]

abbrev coinLaw (I : Type u) : Measure (I → Bool) :=
  Measure.infinitePi fun _ : I => coinBit

/-- Restriction of the independent fair product law to the actual cylinder algebra. -/
def coinCharge (I : Type u) : FinitePositiveEventCharge (coinAlgebra I) where
  value E := coinLaw I E.1
  empty := measure_empty
  finite_univ := measure_ne_top _ _
  add_disjoint _ F hd :=
    measure_union hd (MeasurableSet.of_mem_measurableCylinders (α := fun _ : I => Bool) F.2)

theorem coinCharge_probability (I : Type u) :
    (coinCharge I).value ⟨univ,(coinAlgebra I).univ_mem⟩ = 1 :=
  show coinLaw I univ = 1 from measure_univ

def coinEvent (i : I) : (coinAlgebra I).Event := by
  let j : ({i} : Finset I) := ⟨i,Finset.mem_singleton_self i⟩
  refine ⟨{x | x i = true},?_⟩
  exact (mem_measurableCylinders (α := fun _ : I => Bool) _).mpr
    ⟨{i},{x | x j = true},(measurable_pi_apply (X := fun _ => Bool) j) (measurableSet_singleton true),rfl⟩

theorem coinAlgebra_card (I : Type u) [Infinite I] : #((coinAlgebra I).Event) ≤ #I := by
  classical
  let D (s : Finset I) := {U : Set (s → Bool) // MeasurableSet U}
  let f (z : Σ s, D s) : (coinAlgebra I).Event :=
    ⟨cylinder (α := fun _ : I => Bool) z.1 z.2.1, cylinder_mem_measurableCylinders _ _ z.2.2⟩
  have hf : Surjective f := by
    intro E
    obtain ⟨s,U,hU,he⟩ := (mem_measurableCylinders (α := fun _ : I => Bool) _).mp E.2
    exact ⟨⟨s,⟨U,hU⟩⟩,Subtype.ext he.symm⟩
  have hD (s : Finset I) : #(D s) ≤ #I := by
    unfold D
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)
  refine (Cardinal.mk_le_of_surjective hf).trans ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => #I) hD).trans ?_
  rw [Cardinal.sum_const', Cardinal.mk_finset_of_infinite,
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)]

private theorem coin_word (s : Finset I) (w : I → Bool) :
    coinLaw I (Set.pi (↑s) (fun i => {w i})) = (1 / 2 : ℝ≥0∞) ^ s.card := by
  rw [coinLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [coinBit_singleton, Finset.prod_const]

private theorem coin_pair {i j : I} (h : i ≠ j) (a b : Bool) :
    coinLaw I {x | x i = a ∧ x j = b} = (1 / 2 : ℝ≥0∞) ^ 2 := by
  classical
  let w (k : I) := if k = i then a else b
  have eq : {x : I → Bool | x i = a ∧ x j = b} =
      Set.pi (↑({i,j} : Finset I)) (fun k => {w k}) := by
    ext x
    simp [w,h.symm]
  rw [eq,coin_word]
  simp [h]

theorem coinEvent_distance {i j : I} (h : i ≠ j) :
    ((coinCharge I).value (evDelta (coinEvent i) (coinEvent j))).toReal = 1 / 2 := by
  let L := {x : I → Bool | x i = true ∧ x j = false}
  let R := {x : I → Bool | x i = false ∧ x j = true}
  have hd : Disjoint L R := Set.disjoint_left.mpr fun _ hl hr => by
    exact (by decide : true ≠ false) (hl.1.symm.trans hr.1)
  have hr : MeasurableSet R := ((measurable_pi_apply (X := fun _ => Bool) i) (measurableSet_singleton false)).inter
    ((measurable_pi_apply (X := fun _ => Bool) j) (measurableSet_singleton true))
  have he : (evDelta (coinEvent i) (coinEvent j)).1 = L ∪ R := by
    ext x
    change ((x i = true ∧ ¬x j = true) ∨ (x j = true ∧ ¬x i = true)) ↔
      (x i = true ∧ x j = false) ∨ (x i = false ∧ x j = true)
    cases x i <;> cases x j <;> decide
  change (coinLaw I (evDelta (coinEvent i) (coinEvent j)).1).toReal = _
  rw [he,measure_union hd hr,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    show coinLaw I L = _ from coin_pair h true false, show coinLaw I R = _ from coin_pair h false true]
  norm_num

/-- Each Stone point lies in clopens of mass at most 2⁻ⁿ for every n. -/
theorem coinCharge_atomless (I : Type u) [Infinite I] : NullSingletonClass (stoneLaw (coinCharge I)) := by
  classical
  constructor
  intro z
  have coord (i : I) : ∃ a : Bool, ∃ E : (coinAlgebra I).Event,
      E.1 = {x | x i = a} ∧ z ∈ rawStoneHat (coinAlgebra I) E := by
    by_cases h : z ∈ rawStoneHat (coinAlgebra I) (coinEvent i)
    · exact ⟨true,coinEvent i,rfl,h⟩
    · refine ⟨false,evCompl (coinEvent i),?_,?_⟩
      · ext x
        change (¬ x i = true) ↔ x i = false
        cases x i <;> decide
      · rw [evCompl,rawStoneHat_compl]
        exact h
  choose w V hV hz using coord
  let m := coinCharge I
  have upper (n : ℕ) : (stoneLaw m).real {z} ≤ (1 / 2 : ℝ) ^ n := by
    obtain ⟨s,hs⟩ := Finset.exists_card_eq (α := I) n
    let E : (coinAlgebra I).Event := ⟨⋂ i ∈ s, (V i).1, (coinAlgebra I).biInter_mem s V⟩
    have hsub : {z} ⊆ rawStoneHat (coinAlgebra I) E := by
      rw [Set.singleton_subset_iff]
      change z ∈ rawStoneHat (coinAlgebra I) ⟨_,(coinAlgebra I).biInter_mem s V⟩
      rw [rawStoneHat_biInter]
      exact mem_iInter₂.mpr fun i _ => hz i
    have he : E.1 = Set.pi (↑s) (fun i => {w i}) := by
      ext x
      change x ∈ (⋂ i ∈ s, (V i).1) ↔ _
      simp only [mem_iInter,hV,mem_ofPred_eq,Set.mem_pi,Set.mem_singleton_iff,Finset.mem_coe]
    apply (measureReal_mono hsub (measure_ne_top (stoneLaw m) _)).trans
    rw [Measure.real,stoneLaw,rawChargeRadon_hat]
    change (coinLaw I E.1).toReal ≤ _
    rw [he,coin_word,hs]
    norm_num
  apply (measureReal_eq_zero_iff (measure_ne_top (stoneLaw m) {z})).mp
  apply le_antisymm _ measureReal_nonneg
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) upper

#print axioms coinCharge_probability
#print axioms coinAlgebra_card
#print axioms coinEvent_distance
#print axioms coinCharge_atomless

end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
