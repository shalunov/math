import IUPrinted15121ActualModularAbelianOriginAndAffineCoefficients
import IUPrinted15121ActualFiniteBooleanCoefficientBasisAndExponentModule
import IUPrinted15121ActualPointedCoefficientTensorTransportAcrossStonePowers
import IUPrinted15121ActualAtomlessBooleanHostAtEveryInfiniteCardinal
import IUPrinted15121ActualResidualOrdinaryHostCosts
import Mathlib.Tactic.Choose

open Module
open scoped BigOperators Cardinal

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- The actual inclusion preserves all operations of the original
algebra, not just the underlying additive group or a reduct. -/
def affineBooleanPowerEmbedding {B D I J : Type u} [BooleanAlgebra B] [BooleanAlgebra D]
    [Finite A] [AddCommGroup A] {e : ℕ} [Module (ZMod e) A] [NeZero e]
    (b : Basis I (ZMod e) (LocallyConstant (StonePoint B) (ZMod e)))
    (d : Basis J (ZMod e) (LocallyConstant (StonePoint D) (ZMod e)))
    (ι : I ↪ J) (i₀ : I) (j₀ : J) (h₀ : b i₀ = 1) (h₁ : d j₀ = 1) (hi : ι i₀ = j₀)
    (c : σ.Op → A) (f : ∀ p : σ.Op, Fin (σ.arity p) → A →ₗ[ZMod e] A)
    (h : ∀ (p : σ.Op) (x : Fin (σ.arity p) → A),
      AlgebraOf.eval p x = c p + ∑ i, f p i (x i)) :
    Hom σ (BooleanPower B A) (BooleanPower D A) where
  toFun := pointedPowerModuleMap b d ι
  preserves p x := by
    have onPower {C : Type u} [BooleanAlgebra C] (y : Fin (σ.arity p) → BooleanPower C A) :
        AlgebraOf.eval p y = LocallyConstant.const _ (c p) + ∑ i, (y i).map (f p i) := by
      apply LocallyConstant.ext
      intro q
      have hsum := map_sum (LocallyConstant.evalₗ (ZMod e) q)
        (fun i => (y i).map (f p i)) Finset.univ
      change (∑ i, (y i).map (f p i)) q = ∑ i, f p i (y i q) at hsum
      change AlgebraOf.eval p (fun i => y i q) = c p + (∑ i, (y i).map (f p i)) q
      rw [hsum,h]
    let L := pointedPowerModuleMap (M := A) b d ι
    change L (AlgebraOf.eval p x) = AlgebraOf.eval p (fun i => L (x i))
    have hConst : L (LocallyConstant.const (StonePoint B) (c p)) =
        LocallyConstant.const (StonePoint D) (c p) :=
      pointedPowerModuleMap_const b d ι i₀ j₀ h₀ h₁ hi (c p)
    have hMap (i : Fin (σ.arity p)) : L ((x i).map (f p i)) = (L (x i)).map (f p i) :=
      pointedPowerModuleMap_commutes b d ι (f p i) (x i)
    calc
      L (AlgebraOf.eval p x) = L (LocallyConstant.const _ (c p) + ∑ i, (x i).map (f p i)) :=
        congrArg L (onPower x)
      _ = LocallyConstant.const _ (c p) + ∑ i, (L (x i)).map (f p i) := by
        simp only [map_add,map_sum,hConst,hMap]
      _ = AlgebraOf.eval p (fun i => L (x i)) := (onPower (fun i => L (x i))).symm

private theorem actualPointedEmbeddingOfLE {I J : Type u} (h : #I ≤ #J) (i₀ : I) (j₀ : J) :
    ∃ e : I ↪ J, e i₀ = j₀ := by
  classical
  obtain ⟨f⟩ := (Cardinal.le_def I J).1 h
  exact ⟨f.trans (Equiv.swap (f i₀) j₀).toEmbedding,Equiv.swap_apply_left (f i₀) j₀⟩

/-- The one actual receiving Boolean power is selected before the
guest. The source and target coefficients are always those of the
same finite algebra over its own exponent. -/
theorem exists_one_abelian_boolean_power_host [Finite A] {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ D : BooleanCarrier.{u}, #D.Carrier = κ ∧ #(BooleanPower D.Carrier A) ≤ κ ∧
      ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], #(BooleanPower B A) ≤ κ →
        ∃ j : Hom σ (BooleanPower B A) (BooleanPower D.Carrier A), Function.Injective j.toFun := by
  classical
  obtain ⟨D,bi,hD,hNt,_⟩ := ActualAtomlessBase.actual_atomless_boolean_base_at_cardinal κ hκ
  let _ : BooleanAlgebra D := bi
  let _ : Nontrivial D := hNt
  let C : BooleanCarrier.{u} := { Carrier := D, instBoolean := bi, instNontrivial := hNt }
  refine ⟨C,hD,booleanPower_card_le_infinite κ hκ hD.le,?_⟩
  cases subsingleton_or_nontrivial A with
  | inl hSub =>
    let _ : Subsingleton A := hSub
    intro B _ _ _
    obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
    exact ⟨BooleanPower.compose BooleanPower.constHom (BooleanPower.evalHom p),
      fun x y _ => LocallyConstant.ext (fun q => Subsingleton.elim (x q) (y q))⟩
  | inr hNon =>
    let _ : Nontrivial A := hNon
    obtain ⟨z,w,hw⟩ := exists_pair_ne A
    obtain ⟨grp,hf⟩ := ActualDifferenceTerm.actual_affine_coefficients_of_modular_zero_total_commutator
      hA hT hδ z
    let _ : AddCommGroup A := grp
    let e := AddMonoid.exponent A
    let _ : Module (ZMod e) A := actualExponentModule A
    have he : e ≠ 0 := actualExponent_nonzero A
    let _ : NeZero e := ⟨he⟩
    choose c f h using hf
    let fL (p : σ.Op) (i : Fin (σ.arity p)) : A →ₗ[ZMod e] A :=
      actualAffineCoeffLinearMap (f p i)
    obtain ⟨d,hOne⟩ := infinite_boolean_coefficient_basis_at_top (B := D) (e := e) (hD.symm ▸ hκ) he
    intro B _ _ hB
    have hbase : #B ≤ κ := (BooleanPower.base_card_le_actual_power (σ := σ) z w hw).trans hB
    have chooseBasis : ∃ (I : Type u) (b : Basis I (ZMod e) (LocallyConstant (StonePoint B) (ZMod e)))
        (i : I), b i = 1 ∧ #I ≤ #D := by
      by_cases hFin : Finite B
      · let _ : Finite B := hFin
        let _ : Finite (StonePoint B) := finite_stone_points
        obtain ⟨b,i,hi⟩ := finite_boolean_coefficient_basis_with_one (R := ZMod e) (B := B)
        exact ⟨StonePoint B,b,i,hi,((Cardinal.mk_lt_aleph0 (α := StonePoint B)).le.trans hκ).trans hD.ge⟩
      · let _ : Infinite B := not_finite_iff_infinite.1 hFin
        obtain ⟨b,hb⟩ := infinite_boolean_coefficient_basis_at_top (e := e) (Cardinal.aleph0_le_mk B) he
        exact ⟨B,b,⊤,hb,hbase.trans hD.ge⟩
    obtain ⟨I,b,i₀,h₀,hI⟩ := chooseBasis
    obtain ⟨ι,hi⟩ := actualPointedEmbeddingOfLE hI i₀ (⊤ : D)
    have hF (p : σ.Op) (x : Fin (σ.arity p) → A) :
        AlgebraOf.eval p x = c p + ∑ i, fL p i (x i) := h p x
    exact ⟨affineBooleanPowerEmbedding b d ι i₀ ⊤ h₀ hOne hi c fL hF,
      pointedPowerModuleMap_injective b d ι⟩

theorem printed_abelian_boolean_and_residual_host_minimum [Finite A] {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (BooleanPowerHostCosts (σ := σ) A «λ» κ) 1 ∧ IsLeast (ResidualHostCosts (σ := σ) A «λ» κ) 1 := by
  obtain ⟨D,_,hs,hu⟩ := exists_one_abelian_boolean_power_host hA hT hδ κ (hlam.trans hlamκ)
  obtain ⟨G,_,hg,_⟩ := exists_one_abelian_boolean_power_host hA hT hδ «λ» hlam
  have hp : IsLeast (BooleanPowerHostCosts (σ := σ) A «λ» κ) 1 := by
    constructor
    · exact ⟨PUnit.{u+1},fun _ => D,Cardinal.mk_eq_one _,⟨fun _ => hs,
        fun B _ _ hb => by
          obtain ⟨j,hj⟩ := hu B (hb.trans hlamκ)
          exact ⟨PUnit.unit,j,hj⟩⟩⟩
    · rintro n ⟨I,H,rfl,hH⟩
      obtain ⟨i,_,_⟩ := hH.2 G.Carrier hg
      exact Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero_iff.2 ⟨i⟩)
  exact ⟨hp,by rwa [residualHostCosts_eq_powerHostCosts «λ» κ hlam hlamκ]⟩

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.affineBooleanPowerEmbedding
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.exists_one_abelian_boolean_power_host
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.printed_abelian_boolean_and_residual_host_minimum
