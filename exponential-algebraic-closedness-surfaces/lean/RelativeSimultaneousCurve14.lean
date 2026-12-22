module
public import RelativeReverseEquation14

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra ℂ R]
    [Algebra R K] [Algebra R[X] K] [Algebra ℂ K]
    [IsScalarTower ℂ R[X] K] [IsScalarTower R R[X] K] [FaithfulSMul R[X] K]
    [Algebra.IsAlgebraic R[X] K] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Relative curve selection for an arbitrary prescribed finite family of
    regular functions: every one is nonconstant on the SAME residue curve,
    above EVERY complex base point in ONE principal open. The reciprocal
    algebraicity conditions are generic field facts, not fiber assumptions. -/
theorem simultaneous_curve_place (z : ι → K)
    (u : κ → Algebra.adjoin R[X] (range z))
    (recip : ∀ i, IsAlgebraic (Algebra.adjoin R {(u i).val}) (algebraMap R[X] K X)) :
    ∃ d : R, d ≠ 0 ∧ ∀ σ : R →ₐ[ℂ] ℂ, σ d ≠ 0 →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L)
        (φ : Algebra.adjoin R[X] (range z) →ₐ[ℂ] L),
        Algebra.trdeg ℂ L = 1 ∧
        (∀ a : R, φ (algebraMap R[X] _ (C a)) = algebraMap ℂ L (σ a)) ∧
        ∀ i, Transcendental ℂ (φ (u i)) := by
  classical
  let S := Algebra.adjoin R[X] (range z)
  let rel (i : κ) := (reverseEquation_of_algebraic _ _ (recip i)).some
  let b (i : κ) : R[X] := (rel i).p.coeff (rel i).mark
  let extra (i : κ) : K := (aeval (u i).val (b i))⁻¹
  let g : ι ⊕ κ → K := Sum.elim z extra
  let H := Algebra.adjoin R[X] (range g)
  have sub : S ≤ H := Algebra.adjoin_mono (by rintro _ ⟨i,rfl⟩; exact ⟨.inl i,rfl⟩)
  let j := (Subalgebra.inclusion sub).restrictScalars ℂ
  let y (i : κ) : H := j (u i)
  let t : H := algebraMap R[X] H X
  let _ : Algebra R H := (algebraMap R K).codRestrict H.toSubring
    (fun a => by rw [IsScalarTower.algebraMap_apply R R[X] K]; exact H.algebraMap_mem _ ) |>.toAlgebra
  have jbase (a : R) : algebraMap R H a = algebraMap R[X] H (C a) := Subtype.ext (by
    change algebraMap R K a = algebraMap R[X] K (C a)
    rw [IsScalarTower.algebraMap_apply R R[X] K]; rfl)
  let ev := (H.val).toRingHom
  have evcomp (i : κ) : ev.comp (aeval (R := R) (y i)).toRingHom = (aeval (R := R) (u i).val).toRingHom := by
    ext1
    · ext a; simp [ev]; rfl
    · simp [ev,y,j]
  have eq (i : κ) : (rel i).p.eval₂ (aeval (y i)).toRingHom t = 0 := by
    apply Subtype.val_injective
    change ev ((rel i).p.eval₂ (aeval (y i)).toRingHom t) = ev 0
    rw [hom_eval₂,evcomp,map_zero]
    exact (rel i).root
  have unit (i : κ) : IsUnit (aeval (y i) (b i)) := by
    let z' : H := ⟨extra i,Algebra.subset_adjoin (mem_range_self (f := g) (.inr i))⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨z',Subtype.ext ?_⟩
    change ev (aeval (y i) (b i)) * extra i = 1
    rw [show ev (aeval (y i) (b i)) = aeval (u i).val (b i) from DFunLike.congr_fun (evcomp i) (b i)]
    exact mul_inv_cancel₀ (rel i).nonzero
  obtain ⟨d,hd,fiber⟩ := parameter_curve_place (R := R) g (fun i => Algebra.IsAlgebraic.isAlgebraic _)
  refine ⟨d,hd,fun σ hs => ?_⟩
  obtain ⟨L,_,_,ν,dim,base,ht⟩ := fiber σ hs
  refine ⟨L,inferInstance,inferInstance,ν.comp j,dim,base,fun i => ?_⟩
  have agree : ν.toRingHom.comp (algebraMap R H) = (algebraMap ℂ L).comp σ.toRingHom := by
    ext1 a; exact (congrArg ν (jbase a)).trans (base a)
  exact reverseEquation_persists σ.toRingHom ν.toRingHom agree t (y i) (rel i).p (rel i).mark
    ((unit i).map ν).ne_zero (eq i) ht

end EAC.ResultI.Count.HP.Path.Relative
end
