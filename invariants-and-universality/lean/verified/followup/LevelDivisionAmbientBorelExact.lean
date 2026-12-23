module
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
universe u v

namespace InvariantsUniversality.LevelDivision
open scoped Code BigOperators Classical
open Code IU.Root.Ch17.JointGroups
noncomputable section

theorem ambientTorsion_borel {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    MeasurableSet (ambientTorsion X : Set (AmbientDivisible X)) := by
  let : StandardBorelSpace (AmbientDivisible X) := codedFinsupp_standardBorel hX
  change MeasurableSet {x : AmbientDivisible X | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  refine measurable_exists _ (fun n => ?_)
  by_cases hn : 0 < n
  · simp only [hn, true_and, ← natCast_zsmul]
    have hs : Measurable (fun x : AmbientDivisible X => (n : ℤ) • x) :=
      (codedFinsupp_zsmul_measurable hX).comp (measurable_const.prodMk measurable_id)
    exact measurableSet_eq_fun hs measurable_const
  · simp only [hn, false_and, Set.ofPred_false, MeasurableSet.empty]

theorem torsionValues_equiv_borel {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (torsionValues_equiv_ambientTorsion X) ∧
      Measurable (torsionValues_equiv_ambientTorsion X).symm := by
  have he : Measurable (embedTorsion : TorsionValues X → AmbientDivisible X) :=
    finsupp_mapRange_measurable hX (fun a => (0,a)) rfl (measurable_of_countable _)
  have hp : Measurable (projectTorsion : AmbientDivisible X → TorsionValues X) :=
    finsupp_mapRange_measurable hX Prod.snd rfl (measurable_of_countable _)
  constructor
  · exact he.subtype_mk
  · have e (x : ambientTorsion X) :
        (torsionValues_equiv_ambientTorsion X).symm x = projectTorsion x.val := by
      obtain ⟨f,rfl⟩ := (torsionValues_equiv_ambientTorsion X).surjective x
      rw [AddEquiv.symm_apply_apply]
      ext y
      change f y = projectTorsion (embedTorsion f) y
      simp only [projectTorsion_apply, embedTorsion_apply]
    change Measurable (fun x : ambientTorsion X => (torsionValues_equiv_ambientTorsion X).symm x)
    simp_rw [e]
    exact hp.comp measurable_subtype_coe

end
end InvariantsUniversality.LevelDivision
#print axioms InvariantsUniversality.LevelDivision.torsionValues_equiv_borel
