module
public import WeightedTwoScale15
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Module.Projective
@[expose] public section
noncomputable section
open Set Module
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {n : ℕ} {Z : Type} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z]

/-- The kernel of an integral row-valued test with torsion-free target
is a direct summand of the *integral* lattice, not just of its
rationalization. -/
theorem kernel_complement (F : Row n →ₗ[ℤ] Z) :
    ∃ D : Submodule ℤ (Row n), IsCompl F.ker D := by
  classical
  let _ : Module ℤ F.range := F.range.module
  let _ : Module.Finite ℤ F.range := Module.Finite.range F
  obtain ⟨s,right⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let f := F.rangeRestrict
  have back (v:F.range) : f (s v)=v := LinearMap.congr_fun right v
  have forward (v:Row n) : F (s (f v))=F v := congrArg Subtype.val (back (f v))
  let P := LinearMap.id (R:=ℤ) (M:=Row n) - s.comp f
  have inK (v:Row n) : P v∈F.ker := by
    change F (v-s (f v))=0
    rw [map_sub,forward,sub_self]
  let proj := P.codRestrict F.ker inK
  refine ⟨proj.ker,LinearMap.isCompl_of_proj (fun v=>?_ )⟩
  apply Subtype.ext
  change v.val-s (f v.val)=v.val
  have zer : f v.val=0 := Subtype.ext v.2
  rw [zer,map_zero,sub_zero]

/-- A basis with a literal slow-index set and exact recognition by
coordinates: the test vanishes if and only if every fast coefficient
in the paired integer coordinates vanishes. -/
theorem integer_adapted_basis (F : Row n →ₗ[ℤ] Z) :
    ∃ (B : Basis (Fin n) ℤ (Row n)) (slow : Set (Fin n)),
      ∀ r : Row n,F r=0 ↔ ∀ j∉slow,B.repr r j=0 := by
  classical
  obtain ⟨D,dis⟩ := kernel_complement F
  let A := Module.finBasis ℤ F.ker
  let C := Module.finBasis ℤ D
  let e := Submodule.prodEquivOfIsCompl F.ker D dis
  let T := (A.prod C).map e
  let J := Fin (finrank ℤ F.ker) ⊕ Fin (finrank ℤ D)
  have card : Fintype.card J=n := by
    simpa only [Row,Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using (Module.finrank_eq_card_basis T).symm
  let η := Fintype.equivFinOfCardEq card
  let B := T.reindex η
  let U := range (fun j:Fin (finrank ℤ F.ker)=>η (.inl j))
  have right (r:Row n) (j:Fin (finrank ℤ D)) :
      B.repr r (η (.inr j))=C.repr (e.symm r).2 j := by simp [B,T,Basis.reindex_apply]
  have notU (j:Fin (finrank ℤ D)) : η (.inr j)∉U := by
    rintro ⟨k,eq⟩
    exact Sum.inl_ne_inr (η.injective eq)
  refine ⟨B,U,fun r=>?_⟩
  have key : (e.symm r).2=0 ↔ F r=0 := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ dis
  constructor
  · intro zero j out
    obtain ⟨i,rfl⟩ := η.surjective j
    cases i with
    | inl i => exact (out ⟨i,rfl⟩).elim
    | inr i => rw [right,key.mpr zero,map_zero,Finsupp.zero_apply]
  · intro vanish
    apply key.mp
    apply C.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply,←right]
    exact vanish _ (notU i)

end EAC.ResultI.Weighted15
end
