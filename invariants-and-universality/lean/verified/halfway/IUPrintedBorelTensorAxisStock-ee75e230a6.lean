module
public import FixedBorelIntegralTensorExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Coordinates LevelDivision.Code LevelDivision SuccessiveRoots Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section
universe u v

structure BorelAddStructure (X : Type u) [AddCommGroup X] [MeasurableSpace X] : Prop where
  std : StandardBorelSpace X
  add : Measurable (fun p : X×X=>p.1+p.2)
  neg : Measurable (fun x : X=>-x)

theorem BorelAddStructure.prod {X : Type u} {Y : Type v}
    [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    (hX : BorelAddStructure X) (hY : BorelAddStructure Y) : BorelAddStructure (X×Y) := by
  let _ := hX.std
  let _ := hY.std
  exact ⟨inferInstance,(hX.add.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (hY.add.comp (measurable_fst.snd.prodMk measurable_snd.snd)),
    (hX.neg.comp measurable_fst).prodMk (hY.neg.comp measurable_snd)⟩

theorem BorelAddStructure.pi {I : Type u} [Countable I] {X : I→Type v}
    [∀ i,AddCommGroup (X i)] [∀ i,MeasurableSpace (X i)]
    (hX : ∀ i,BorelAddStructure (X i)) : BorelAddStructure (∀ i,X i) := by
  let _ (i : I) := (hX i).std
  exact ⟨inferInstance,Measurable.of_eval fun i=>(hX i).add.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
     ((measurable_pi_apply i).comp measurable_snd)),
    Measurable.of_eval fun i=>(hX i).neg.comp (measurable_pi_apply i)⟩

theorem BorelAddStructure.subgroup {X : Type u} [AddCommGroup X] [MeasurableSpace X]
    (hX : BorelAddStructure X) (K : AddSubgroup X) (hK : MeasurableSet (K : Set X)) :
    BorelAddStructure K := by
  let _ := hX.std
  exact ⟨hK.standardBorel,(hX.add.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd))).subtype_mk,
    (hX.neg.comp measurable_subtype_coe).subtype_mk⟩

theorem BorelAddStructure.killedBy {X : Type u} [AddCommGroup X] [MeasurableSpace X]
    (hX : BorelAddStructure X) (n : ℕ) : BorelAddStructure (killedBy X n) := by
  let _ := hX.std
  apply hX.subgroup
  have m : Measurable (fun x : X=>n • x) := by
    simpa only [Function.comp_def,id_eq,natCast_zsmul] using
      (zsmul_measurable_of_add_neg hX.add hX.neg).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x : X=>((n : ℤ),x)))
  exact (m (measurableSet_singleton (0 : X))).congr (Set.ext fun x=>mem_killedBy.symm)

theorem baddFixedAmbient : BorelAddStructure FixedAmbient :=
  ⟨fixedAmbient_standardBorel,fixedAmbient_add,fixedAmbient_neg⟩

theorem baddCodedAxis {C : Type*} [AddCommGroup C] [MeasurableSpace C] [StandardBorelSpace C] [Countable C]
    [DiscreteMeasurableSpace C] : BorelAddStructure (CantorLex→₀ C) := by
  refine ⟨codedFinsupp_standardBorel cantorLex_measurable_lt,codedFinsupp_add_measurable cantorLex_measurable_lt,?_⟩
  simpa only [Function.comp_def,id_eq,neg_one_zsmul] using
    (codedFinsupp_zsmul_measurable (C:=C) cantorLex_measurable_lt).comp
      ((measurable_const : Measurable (fun _ : CantorLex→₀ C => (-1 : ℤ))).prodMk measurable_id)

theorem baddCompletion : BorelAddStructure RAxis := by
  have bs (n : ℕ) : BorelAddStructure (Residues CantorLex (Nat.factorial n)) := baddCodedAxis
  have h := BorelAddStructure.pi bs
  exact h.subgroup (factorialCompatible CantorLex) (factorialCompatible_measurable cantorLex_measurable_lt)

theorem baddRootAxis : BorelAddStructure (H UAxis) := by
  let _ : StandardBorelSpace UAxis := cyclicTorsionHost_standard
  exact ⟨h_standardBorel cyclicTorsionHost_add cyclicTorsionHost_neg,
    hAdd_measurable cyclicTorsionHost_add cyclicTorsionHost_neg,
    hNeg_measurable cyclicTorsionHost_add cyclicTorsionHost_neg⟩

theorem baddStratumHost : BorelAddStructure StratumHost :=
  baddCodedAxis.prod ((baddCodedAxis.prod baddCompletion).prod (baddRootAxis.prod baddCompletion))

theorem baddTensorInput (n : ℕ) : BorelAddStructure (TensorInput n) :=
  (BorelAddStructure.pi fun _=>baddStratumHost).prod baddFixedAmbient

#print axioms baddTensorInput
#print axioms BorelAddStructure.killedBy

end
end InvariantsUniversality.BorelTensors
