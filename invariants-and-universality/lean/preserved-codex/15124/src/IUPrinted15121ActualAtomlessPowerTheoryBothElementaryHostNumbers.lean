import IUPrinted15121ActualNativeElementaryModelHostCosts
import IUPrinted15121ActualSameBooleanUltrapowerGermSmallElementaryReceiver
import IUPrinted15121ActualSmallBooleanCoverSkeletonAndAttainedHostMinimum
import IUPrinted15121ActualAbelianOneAtomlessElementaryPowerHost
import IUPrinted15121ActualBothOrdinaryHostNumbersAttained
import IUPrinted15121ActualAtomlessPowerSameBoundCofinalityAndCompleteTheory
import IUPrinted15123ActualNativeLanguageStructureInverseAndHomRead

open Set FirstOrder Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B₀ : Type u} [AlgebraOf σ A]
  [Finite A] [Nonempty A] [BooleanAlgebra B₀] [Nontrivial B₀]

def actualAtomlessPowerTheory (σ : Signature.{v}) (B₀ A : Type u)
    [BooleanAlgebra B₀] [AlgebraOf σ A] : σ.actualFirstOrderLanguage.Theory :=
  σ.actualFirstOrderLanguage.completeTheory (BooleanPower B₀ A)

local notation "𝕃" => σ.actualFirstOrderLanguage
local notation "𝕋" => actualAtomlessPowerTheory σ B₀ A

/-- Keep the same fixed original theory, not the complete theory of
a replacement expanded language. -/
def actualAtomlessPowerTheoryModel (hB₀ : ∀ b : B₀, ¬ IsAtom b)
    (D : BooleanCarrier.{u}) (hD : ∀ d : D.Carrier, ¬ IsAtom d) :
    Language.Theory.ModelType.{v,0,u} 𝕋 where
  Carrier := BooleanPower D.Carrier A
  struc := actualFirstOrderStructure
  is_model := by
    change BooleanPower D.Carrier A ⊨
      σ.actualFirstOrderLanguage.completeTheory (BooleanPower B₀ A)
    rw [actual_atomless_powers_same_complete_theory hB₀ hD]
    exact ⟨fun _ h => h⟩
  nonempty' := ⟨LocallyConstant.const (StonePoint D.Carrier) (Classical.choice ‹Nonempty A›)⟩

structure ActualAtomlessBooleanBoundExtension (B : BooleanCarrier.{u}) (κ : Cardinal.{u}) where
  base : BooleanCarrier.{u}
  bound : #base.Carrier ≤ κ
  atomless : ∀ b : base.Carrier, ¬ IsAtom b
  map : BoundedLatticeHom B.Carrier base.Carrier
  injective_map : Function.Injective map

def actualBoundedAtomlessBooleanExtension (B : BooleanCarrier.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hB : #B.Carrier ≤ κ) : ActualAtomlessBooleanBoundExtension B κ :=
  Classical.choice (show Nonempty (ActualAtomlessBooleanBoundExtension B κ) from by
    obtain ⟨D,hBal,hCard,hNon,hSplit,j,hj⟩ :=
      ActualAtomlessEnlargement.actual_atomless_enlargement_at_bound κ hκ hB
    let _ : BooleanAlgebra D := hBal
    let _ : Nontrivial D := hNon
    let C : BooleanCarrier.{u} := ⟨D⟩
    refine ⟨⟨C,hCard,fun d hd => ?_,j,hj⟩⟩
    obtain ⟨c,hc,hlt⟩ := hSplit d hd.1
    exact hc (hd.2 c hlt))

structure ActualAtomlessTheoryModelBoundExtension
    (M : Language.Theory.ModelType.{v,0,u} 𝕋) (κ : Cardinal.{u}) where
  base : BooleanCarrier.{u}
  bound : #base.Carrier ≤ κ
  powerBound : #(BooleanPower base.Carrier A) ≤ κ
  atomless : ∀ b : base.Carrier, ¬ IsAtom b
  inclusion : M ↪ₑ[𝕃] BooleanPower base.Carrier A

def actualBoundedAtomlessTheoryModelExtension (hB₀ : ∀ b : B₀, ¬ IsAtom b)
    (M : Language.Theory.ModelType.{v,0,u} 𝕋) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hM : #M.Carrier ≤ κ) : ActualAtomlessTheoryModelBoundExtension M κ :=
  Classical.choice (show Nonempty (ActualAtomlessTheoryModelBoundExtension M κ) from by
    let s : σ.actualFirstOrderLanguage.Structure M := M.struc
    let aM : AlgebraOf σ M := actualAlgebraOfFirstOrderStructure s
    let _ : AlgebraOf σ M := aM
    have hNative : @Language.Theory.Model 𝕃 M (@actualFirstOrderStructure σ M aM) 𝕋 := by
      rw [actualFirstOrderStructure_roundtrip s]
      exact M.is_model
    obtain ⟨D,hD,hPD,hAt,⟨e⟩⟩ := actual_atomless_power_model_small_elementary_enlargement
      hB₀ hNative κ hκ hM
    have he : @Language.ElementaryEmbedding 𝕃 M (BooleanPower D.Carrier A) s
        (@actualFirstOrderStructure σ (BooleanPower D.Carrier A) inferInstance) := by
      rw [← actualFirstOrderStructure_roundtrip s]
      exact e
    exact ⟨⟨D,hD,hPD,hAt,he⟩⟩)

/-- Same Boolean host roster, enlarged once at κ; arbitrary model
guests use the original same-bound Boolean ultrapower and small cut at λ. -/
theorem actual_booleanCosts_subset_atomlessElementaryCosts (hB₀ : ∀ b : B₀, ¬ IsAtom b)
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hκ : ℵ₀ ≤ κ) :
    BooleanHostCosts «λ» κ ⊆ ActualElementaryModelHostCosts 𝕋 «λ» κ := by
  rintro n ⟨I,H,hn,hH⟩
  let C (i : I) := actualBoundedAtomlessBooleanExtension (H i) κ hκ (hH.1 i)
  let host (i : I) := actualAtomlessPowerTheoryModel (σ := σ) (A := A) hB₀ (C i).base (C i).atomless
  refine ⟨I,host,hn,fun i => booleanPower_card_le_infinite κ hκ (C i).bound,?_⟩
  intro M hM
  let D := actualBoundedAtomlessTheoryModelExtension hB₀ M «λ» hlam hM
  obtain ⟨i,e,he⟩ := hH.2 D.base.Carrier D.bound
  let j := (C i).map.comp e
  let f := actual_boolean_power_elementary_of_atomless (σ := σ) (A := A)
    j ((C i).injective_map.comp he) D.atomless (C i).atomless
  exact ⟨i,⟨f.comp D.inclusion⟩⟩

/-- Same elementary host roster, with one actual fixed-r power of
each resulting Boolean base. Nothing here uses the false converse
with a prescribed, unpowered target Boolean algebra. -/
theorem actual_atomlessElementaryCosts_subset_booleanCosts [Finite σ.Op]
    (hB₀ : ∀ b : B₀, ¬ IsAtom b) (T : Set (Equation σ)) (hA : ModelsEquations T A)
    (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b)
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hκ : ℵ₀ ≤ κ) :
    ActualElementaryModelHostCosts 𝕋 «λ» κ ⊆ BooleanHostCosts «λ» κ := by
  obtain ⟨r,hr,hDetector⟩ := printed_universal_detector_15_12_2 T hA hT hδ
  rintro n ⟨I,H,hn,hSize,hHits⟩
  let C (i : I) := actualBoundedAtomlessTheoryModelExtension hB₀ (H i) κ hκ (hSize i)
  let hosts (i : I) : BooleanCarrier.{u} := finiteEnlargedBooleanHost r hr (C i).base
  refine ⟨I,hosts,hn,⟨fun i => finite_boolean_power_card_le_infinite r κ hκ (C i).bound,?_⟩⟩
  intro B iB nB hB
  let B' : BooleanCarrier.{u} := ⟨B⟩
  let D := actualBoundedAtomlessBooleanExtension B' «λ» hlam hB
  let N := actualAtomlessPowerTheoryModel (σ := σ) (A := A) hB₀ D.base D.atomless
  obtain ⟨i,⟨e⟩⟩ := hHits N (booleanPower_card_le_infinite «λ» hlam D.bound)
  let f := (C i).inclusion.comp e
  let j : Hom σ (BooleanPower D.base.Carrier A) (BooleanPower (C i).base.Carrier A) :=
    ⟨f,fun o x => f.map_fun ⟨o,rfl⟩ x⟩
  have hj : Function.Injective j.toFun := f.injective
  obtain ⟨g,hg⟩ := hDetector D.base.Carrier (C i).base.Carrier j hj
  exact ⟨i,g.comp D.map,hg.comp D.injective_map⟩

theorem printed_nonabelian_atomless_theory_costs_15_12_1 [Finite σ.Op]
    (hB₀ : ∀ b : B₀, ¬ IsAtom b) (T : Set (Equation σ)) (hA : ModelsEquations T A)
    (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b)
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hlamκ : «λ» ≤ κ) :
    ActualElementaryModelHostCosts 𝕋 «λ» κ = BooleanHostCosts «λ» κ := by
  exact Set.Subset.antisymm
    (actual_atomlessElementaryCosts_subset_booleanCosts hB₀ T hA hT hδ «λ» κ hlam (hlam.trans hlamκ))
    (actual_booleanCosts_subset_atomlessElementaryCosts hB₀ «λ» κ hlam (hlam.trans hlamκ))

theorem printed_abelian_atomless_theory_minimum_15_12_1
    (hB₀ : ∀ b : B₀, ¬ IsAtom b) (hBcard : #B₀ ≤ ℵ₀)
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b)
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (ActualElementaryModelHostCosts 𝕋 «λ» κ) 1 := by
  obtain ⟨D,_,hD,hAt,hTo⟩ :=
    actual_abelian_one_atomless_elementary_power_host hA hT hδ κ (hlam.trans hlamκ)
  let host := actualAtomlessPowerTheoryModel (σ := σ) (A := A) hB₀ D hAt
  let guest := actualAtomlessPowerTheoryModel (σ := σ) (A := A) hB₀ ⟨B₀⟩ hB₀
  constructor
  · refine ⟨PUnit.{u+1},fun _ => host,Cardinal.mk_eq_one _,fun _ => hD,?_⟩
    intro M hM
    let C := actualBoundedAtomlessTheoryModelExtension hB₀ M «λ» hlam hM
    obtain ⟨j⟩ := hTo C.base.Carrier C.atomless (C.bound.trans hlamκ)
    exact ⟨PUnit.unit,⟨j.comp C.inclusion⟩⟩
  · exact fun _ hc => actualElementaryModelHostCosts_one_le 𝕋 guest
      (booleanPower_card_le_infinite «λ» hlam (hBcard.trans hlam)) hc

theorem printed_atomless_theory_host_minimum_15_12_1 [Finite σ.Op]
    (hB₀ : ∀ b : B₀, ¬ IsAtom b) (hBcard : #B₀ ≤ ℵ₀)
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (ActualElementaryModelHostCosts 𝕋 «λ» κ) (printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ) := by
  classical
  by_cases h : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b
  · rw [printedOrdinaryHostNumber15121,ite_eq_left h]
    exact printed_abelian_atomless_theory_minimum_15_12_1 hB₀ hBcard T hA hT h «λ» κ hlam hlamκ
  · have hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b := by
      by_contra hn
      exact h (fun a b hab => Classical.byContradiction (fun hne => hn ⟨a,b,hab,hne⟩))
    rw [printedOrdinaryHostNumber15121,ite_eq_right h,
      printed_nonabelian_atomless_theory_costs_15_12_1 hB₀ T hA hT hδ «λ» κ hlam hlamκ]
    exact booleanHostCosts_minimum_attained «λ» κ hlamκ

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.printed_nonabelian_atomless_theory_costs_15_12_1
#print axioms InvariantsUniversality.ResidualDetector.printed_abelian_atomless_theory_minimum_15_12_1
#print axioms InvariantsUniversality.ResidualDetector.printed_atomless_theory_host_minimum_15_12_1
