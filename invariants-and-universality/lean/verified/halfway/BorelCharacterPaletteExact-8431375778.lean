module
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical LevelDivision.Code BigOperators
open Function Set MeasureTheory
open LevelDivision LevelDivision.Code
noncomputable section

abbrev CharacterCode (C D : Type*) [AddCommGroup C] [AddCommGroup D] :=
  {f : C → D // f 0 = 0 ∧ ∀ x y, f (x+y) = f x + f y}

def characterCodeEquiv (C D : Type*) [AddCommGroup C] [AddCommGroup D] :
    CharacterCode C D ≃ (C →+ D) where
  toFun z := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
  invFun z := ⟨z,map_zero z,map_add z⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by ext x; rfl

section Template
variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]
variable [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C]
variable [MeasurableSpace D] [StandardBorelSpace D]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem characterCodes_measurableSet (ha : Measurable (fun z : D×D => z.1+z.2)) :
    MeasurableSet {f : C → D | f 0 = 0 ∧ ∀ x y, f (x+y) = f x + f y} := by
  have ha' (x y : C) : Measurable (fun p : C → D => p x+p y) := by
    let j (p : C → D) := (p x,p y)
    have hj : Measurable j := (measurable_pi_apply x).prodMk (measurable_pi_apply y)
    exact ha.comp hj
  exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (measurable_forall _ (fun x => measurable_forall _ (fun y =>
      measurableSet_eq_fun (measurable_pi_apply (x+y)) (ha' x y))))

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem characterCode_standardBorel (ha : Measurable (fun z : D×D => z.1+z.2)) :
    StandardBorelSpace (CharacterCode C D) := (characterCodes_measurableSet ha).standardBorel

omit [StandardBorelSpace D] in
theorem characterCode_eval_measurable :
    Measurable (fun z : CharacterCode C D × C => z.1.val z.2) :=
  measurable_countable_cases Prod.snd measurable_snd _ (fun c =>
    (measurable_pi_apply c).comp (measurable_subtype_coe.comp measurable_fst))

omit [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C] [MeasurableSpace D] [StandardBorelSpace D] in
def charWordEval {I : Type*} (T : I → CharacterCode C D) : (I →₀ C) →+ D :=
  Finsupp.liftAddHom (fun i => characterCodeEquiv C D (T i))

omit [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C] [MeasurableSpace D] [StandardBorelSpace D] in
theorem charWordEval_on_pack {I : Type*} (T : I → CharacterCode C D) (p : Raw I C) :
    charWordEval T (pack p) = ∑ i : Fin p.1, (T (p.2 i).1).val (p.2 i).2 := by
  unfold pack
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finsupp.liftAddHom_apply_single _ _ _

omit [StandardBorelSpace D] in
theorem charWordEval_joint_measurable {I P : Type*} [LinearOrder I] [Inhabited I] [MeasurableSpace I]
    [MeasurableSpace P] (T : P → I → CharacterCode C D)
    (hT : Measurable (fun z : P×I => T z.1 z.2))
    (hadd : Measurable (fun z : D×D => z.1+z.2)) :
    Measurable (fun z : P × (I →₀ C) => charWordEval (T z.1) z.2) := by
  let F (z : P × Raw I C) (n : ℕ) : D := ∑ i : Fin n, (T z.1 (z.2.2 i).1).val (z.2.2 i).2
  have measurable_sum (n : ℕ) (s : Finset (Fin n)) (f : Fin n → P × Raw I C → D)
      (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (fun z => ∑ i ∈ s, f i z) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact hadd.comp ((hf _ (Finset.mem_insert_self _ _)).prodMk
        (ih (fun i hi => hf _ (Finset.mem_insert_of_mem hi))))
  have hF (n : ℕ) : Measurable (fun z => F z n) := by
    unfold F
    refine measurable_sum n Finset.univ _ (fun i _ => ?_)
    have he : Measurable (fun z : P × Raw I C => z.2.2 i.val) :=
      (rawEntry_measurable i.val).comp measurable_snd
    exact characterCode_eval_measurable.comp ((hT.comp (measurable_fst.prodMk he.fst)).prodMk he.snd)
  have hraw := measurable_countable_cases (fun z : P × Raw I C => z.2.1) measurable_snd.fst
    (fun n z => F z n) hF
  have h : Measurable (fun z : P × (I →₀ C) =>
      F (z.1,(canonicalCode z.2).val) (canonicalCode z.2).val.1) :=
    hraw.comp (measurable_fst.prodMk ((measurable_subtype_coe.comp canonicalCode_measurable).comp
      (measurable_snd : Measurable (Prod.snd : P × (I →₀ C) → I →₀ C))))
  have e (z : P × (I →₀ C)) : F (z.1,(canonicalCode z.2).val) (canonicalCode z.2).val.1 =
      charWordEval (T z.1) z.2 := by
    unfold F
    rw [← charWordEval_on_pack,pack_canonicalCode]
  simp_rw [e] at h
  exact h

end Template
end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.characterCode_standardBorel
#print axioms InvariantsUniversality.BorelTensors.charWordEval_joint_measurable
