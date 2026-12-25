import IUPrinted15122PrintedUniversalDetectorActualOrdinaryBooleanPowerEmbedding
import IUPrinted15121ActualBooleanPowerFunctorialEmbeddingAndFiniteHostLift

open scoped Cardinal
open Set Topology TopologicalSpace

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

structure BooleanCarrier where
  Carrier : Type u
  [instBoolean : BooleanAlgebra Carrier]
  [instNontrivial : Nontrivial Carrier]

attribute [instance] BooleanCarrier.instBoolean BooleanCarrier.instNontrivial

namespace BooleanPower

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

theorem switchedPower_injective {B : Type u} [BooleanAlgebra B]
    (z w : A) (hne : z ≠ w) :
    Function.Injective (fun b : B => switchedPower (σ := σ) b z w) := by
  classical
  have hOrder (b c : B) (h : switchedPower (σ := σ) b z w = switchedPower (σ := σ) c z w) :
      b ≤ c := by
    apply StonePoint.basic_subset_iff.mp
    intro p hb
    by_contra hc
    have he := congrArg (fun f : BooleanPower B A => f p) h
    change ((twoCell (σ := σ) b).toFun (z,w)) p = ((twoCell (σ := σ) c).toFun (z,w)) p at he
    rw [twoCell_apply,twoCell_apply,(StonePoint.mask_true b p).mpr hb,
      (StonePoint.mask_false c p).mpr hc] at he
    exact hne he
  intro b c h
  exact le_antisymm (hOrder b c h) (hOrder c b h.symm)

include σ in
theorem base_card_le_actual_power {B : Type u} [BooleanAlgebra B]
    (z w : A) (hne : z ≠ w) : #(B : Type u) ≤ #(BooleanPower B A) :=
  Cardinal.mk_le_of_injective (switchedPower_injective (σ := σ) z w hne)

end BooleanPower

def BooleanCoverFamily («λ» κ : Cardinal.{u}) {ι : Type u} (H : ι → BooleanCarrier.{u}) : Prop :=
  (∀ i, #((H i).Carrier) ≤ κ) ∧
  ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], #(B : Type u) ≤ «λ» →
    ∃ (i : ι) (e : BoundedLatticeHom B (H i).Carrier), Function.Injective e

def PowerCoverFamily {σ : Signature.{v}} (A : Type u) [AlgebraOf σ A]
    («λ» κ : Cardinal.{u}) {ι : Type u} (H : ι → BooleanCarrier.{u}) : Prop :=
  (∀ i, #(BooleanPower (H i).Carrier A) ≤ κ) ∧
  ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], #(BooleanPower B A) ≤ «λ» →
    ∃ (i : ι) (e : Hom σ (BooleanPower B A) (BooleanPower (H i).Carrier A)), Function.Injective e.toFun

def BooleanHostCosts («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {n | ∃ (ι : Type u) (H : ι → BooleanCarrier.{u}), #ι = n ∧ BooleanCoverFamily «λ» κ H}

def BooleanPowerHostCosts {σ : Signature.{v}} (A : Type u) [AlgebraOf σ A]
    («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {n | ∃ (ι : Type u) (H : ι → BooleanCarrier.{u}), #ι = n ∧ PowerCoverFamily (σ := σ) A «λ» κ H}

def finiteEnlargedBooleanHost (r : ℕ) (hr : 0 < r) (C : BooleanCarrier.{u}) : BooleanCarrier.{u} := by
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  exact { Carrier := Fin r → C.Carrier, instBoolean := inferInstance, instNontrivial := inferInstance }

/-- The printed inequality u_power ≤ u_BA, at the actual independent
guest and host bounds. A large field or a same-size hidden condition
is not involved here. -/
theorem booleanHostCosts_subset_powerHostCosts
    {σ : Signature.{v}} {A : Type u} [Finite A] [AlgebraOf σ A]
    («λ» κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) {z w : A} (hne : z ≠ w) :
    BooleanHostCosts «λ» κ ⊆ BooleanPowerHostCosts (σ := σ) A «λ» κ := by
  rintro n ⟨ι,H,hr,hH⟩
  refine ⟨ι,H,hr,?_⟩
  refine ⟨fun i => booleanPower_card_le_infinite κ hκ (hH.1 i),?_⟩
  intro B _ _ hB
  have hb : #(B : Type u) ≤ «λ» := (BooleanPower.base_card_le_actual_power (σ := σ) z w hne).trans hB
  obtain ⟨i,e,he⟩ := hH.2 B hb
  exact ⟨i,booleanPowerHomOfBooleanHom e,booleanPowerHomOfBooleanEmbedding_injective e he⟩

/-- The printed inequality u_BA ≤ u_power uses the fixed finite
power of every actual Boolean base of a receiving host. -/
theorem powerHostCosts_subset_booleanHostCosts
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hκ : Cardinal.aleph0 ≤ κ) :
    BooleanPowerHostCosts (σ := σ) A «λ» κ ⊆ BooleanHostCosts «λ» κ := by
  obtain ⟨r,hr,hForward⟩ := printed_universal_detector_15_12_2 T hA hT hδ
  obtain ⟨z,w,_,hne⟩ := hδ
  rintro n ⟨ι,H,hn,hH⟩
  let H' : ι → BooleanCarrier.{u} := fun i => finiteEnlargedBooleanHost r hr (H i)
  refine ⟨ι,H',hn,?_⟩
  refine ⟨?_,?_⟩
  · intro i
    change #(Fin r → (H i).Carrier) ≤ κ
    exact finite_boolean_power_card_le_infinite r κ hκ
      ((BooleanPower.base_card_le_actual_power (σ := σ) z w hne).trans (hH.1 i))
  · intro B _ _ hb
    obtain ⟨i,j,hj⟩ := hH.2 B (booleanPower_card_le_infinite «λ» hlam hb)
    obtain ⟨e,he⟩ := hForward B (H i).Carrier j hj
    exact ⟨i,e,he⟩

/-- Equality of the two actual sets of possible host-family cardinals,
hence both original cardinal inequalities before minimizing. This is
the nonabelian Boolean-power clause only. -/
theorem printed_nonabelian_boolean_power_host_costs
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hκ : «λ» ≤ κ) :
    BooleanPowerHostCosts (σ := σ) A «λ» κ = BooleanHostCosts «λ» κ := by
  obtain ⟨z,w,hzw,hne⟩ := hδ
  exact Set.Subset.antisymm
    (powerHostCosts_subset_booleanHostCosts T hA hT ⟨z,w,hzw,hne⟩ «λ» κ hlam (hlam.trans hκ))
    (booleanHostCosts_subset_powerHostCosts (σ := σ) «λ» κ (hlam.trans hκ) hne)

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.booleanHostCosts_subset_powerHostCosts
#print axioms InvariantsUniversality.ResidualDetector.powerHostCosts_subset_booleanHostCosts
#print axioms InvariantsUniversality.ResidualDetector.printed_nonabelian_boolean_power_host_costs
