module
public import RelativePlaceRing14
public import RelativeDimensionPlace14
public import ResidueRelations14

@[expose] public section
noncomputable section
open Set Matrix
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem actual_residue_open (hq : Generic V q) (hV : Surface V) (A : Rows k n) (mx : Maximal V A)
    (B : Rows n k) (C : Rows m n) (D : Rows n m) (dims : k+m=n) (split : B*A+D*C=1)
    (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2))
    (M : ℕ) (Z : Finset (slowField q A)) :
    ∃ g, Principal (imageClosure V A) (fun p => ∀ u, p = graph u →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (φ : ((placeRing q A Z).restrictScalars ℂ) →ₐ[ℂ] L),
        Algebra.trdeg ℂ L = 1 ∧
        fieldMap A (fun i => φ (placeSlow q A Z (.inl i))) = (fun i => algebraMap ℂ L (u i)) ∧
        ShortNonconstant C (fun i => φ (placeSlow q A Z (.inl i))) M ∧
        ∀ j, φ (placeSlow q A Z (.inr j)) = algebraMap ℂ L (Complex.exp (u j))) g := by
  classical
  let _ : Fintype (ShortRows m M) := Fintype.ofFinite _
  have hm : 0 < m := by have := mx.1.2.1; omega
  let a₀ : Row m := fun _ => 1
  have h₀ : a₀ ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hm⟩ : (1:ℤ)=0)
  let f (a : ShortRows m M) := placeLin q A Z (a.val ᵥ* C)
  have tr (a : ShortRows m M) : Transcendental (baseAffine q A) (f a).val := by
    rw [show (f a).val = _ from placeLin_val A Z (a.val ᵥ* C)]
    exact slowLin_transcendental hq hV A mx B C D dims split lo a.val a.property.1
  letI : IsScalarTower ℂ (baseAffine q A) (slowField q A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FaithfulSMul (baseAffine q A) (slowField q A) := (faithfulSMul_iff_algebraMap_injective ..).mpr Subtype.val_injective
  obtain ⟨d,hd,curve⟩ := curve_open_of_degree (R := baseAffine q A) (K := slowField q A) (baseAffine_degree hq hV A mx)
    (slowField_degree hq hV.1.1 A lo hi) _ (slowLin_transcendental hq hV A mx B C D dims split lo a₀ h₀)
    (placeGenerators q A Z) f tr
  obtain ⟨g,hg⟩ := base_principal_specialization hq hV.1.1 A d hd
  refine ⟨g,hg.1,hg.2.1,?_⟩
  rintro p hp hn u rfl
  obtain ⟨σ,hd',coord⟩ := hg.2.2 _ hp hn
  obtain ⟨L,_,_,φ,dim,base,nt⟩ := curve σ hd'
  letI : Algebra (baseAffine q A) (placeRing q A Z) := (placeRing q A Z).algebra
  have evalLin (a : Row n) : φ (placeLin q A Z a) = fieldSum a (fun i => φ (placeSlow q A Z (.inl i))) := by
    simp [placeLin,fieldSum]
  refine ⟨L,inferInstance,inferInstance,φ,dim,?_,?_,?_⟩
  · funext i
    apply (evalLin (A i)).symm.trans
    have e : placeLin q A Z (A i) = algebraMap (baseAffine q A) _ (baseGenerator q A (.inl i)) :=
      Subtype.ext (placeLin_val A Z (A i))
    exact (congrArg φ e).trans ((base _).trans (congrArg (algebraMap ℂ L) (coord (.inl i))))
  · intro a ha hs c he
    apply nt (⟨a,ha,hs⟩ : ShortRows m M)
    change IsAlgebraic ℂ (φ (placeLin q A Z (a ᵥ* C)))
    exact ((evalLin _).trans he) ▸ isAlgebraic_algebraMap c
  · intro i
    have e : placeSlow q A Z (.inr i) = algebraMap (baseAffine q A) _ (baseGenerator q A (.inr i)) := rfl
    exact (congrArg φ e).trans ((base _).trans (congrArg (algebraMap ℂ L) (coord (.inr i))))

end EAC.ResultI.Count.HP.Path.Relative
end
