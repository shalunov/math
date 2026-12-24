module
public import CoordinateLiteralPrimeBasisExact
public import ModularTruncationCoherenceExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum Cardinal LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

def torsionLabels {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : IsTorsionPositive A) (g : BasicSum A →+ B) : A →+ modularTorsion B :=
  ((completionMap g).comp (toBasicCompletion hA)).codRestrict _ (by
    intro x
    obtain ⟨n,hn,hx⟩ := hA x
    exact ⟨n,hn,by rw [← map_nsmul,hx,map_zero]⟩)

theorem labeled_torsion_clipped_joint_rep {A X : Type} [AddCommGroup A]
    (hA : IsTorsionPositive A) (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (g : BasicSum A →+ CyclicSum o) {m : ℕ} (hm : 0 < m) (x : A) (hx : m • x = 0) :
    ∃ b : BasicSum A, m • b = 0 ∧ m • basicMap A b = 0 ∧
      quotientMod A m (basicMap A b) = quotientMod A m x ∧
      ∃ d, clippedCyclicTruncation o ho m hm (torsionLabels hA g x).val - g b = m • d := by
  obtain ⟨b,hkill,hb⟩ := torsionBasic_clipped_rep hA hm x hx
  refine ⟨b,hkill,by rw [← map_nsmul,hkill,map_zero], ?_,?_⟩
  · rw [← quotientOfHom_quotient,hb,toBasicCompletion_recover]
  · suffices e : quotientMod _ m (clippedCyclicTruncation o ho m hm (torsionLabels hA g x).val) =
        quotientMod _ m (g b) by
      obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp e
      exact ⟨d,hd.symm⟩
    rw [clippedCyclicTruncation_rep]
    change reduceModular m hm (completionMap g (toBasicCompletion hA x)) = _
    rw [reduceModular_map,← hb,quotientOfHom_quotient]

theorem labeled_torsion_generator_extension {A X : Type} [AddCommGroup A] (o : X → ℕ)
    (p : FlatBasicIndex A → X)
    (hp : ∀ i, o (p i) = flatBasicOrder (A := A) i) :
    ∃ g : BasicSum A →+ CyclicSum o, ∀ i, g ((flatBasicEquiv A).symm
      (cyclicGenerator flatBasicOrder i)) = cyclicGenerator o (p i) := by
  have annihilates (i : FlatBasicIndex A) : flatBasicOrder i • cyclicGenerator o (p i) = 0 := by
    rw [← hp i]
    unfold cyclicGenerator
    rw [← map_nsmul,cyclicCoeff_killed _,map_zero]
  let g := (cyclicAssemble (n := flatBasicOrder (A := A)) (cyclicGenerator o ∘ p)
    annihilates).comp (flatBasicEquiv A).toAddMonoidHom
  refine ⟨g,fun i => ?_⟩
  change cyclicAssemble _ annihilates ((flatBasicEquiv A)
    ((flatBasicEquiv A).symm (cyclicGenerator flatBasicOrder i))) = _
  rw [AddEquiv.apply_symm_apply,cyclicAssemble_generator]

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.labeled_torsion_clipped_joint_rep
#print axioms InvariantsUniversality.BorelTensors.labeled_torsion_generator_extension
