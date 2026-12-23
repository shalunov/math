module
public import JointGroupsCyclicAlternationExact
public import JointGroupsStageMultilinearExact

@[expose] public section
open scoped Cardinal BigOperators Classical DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem sequenceMk_unit_smul {D : Type u} [AddCommGroup D] (s : ℤˣ) (x : ℕ → D) :
    sequenceMk (s • x) = s • sequenceMk x :=
  map_zsmul sequenceMk (s : ℤ) x

theorem staged_alternation {A D : Type u} [AddCommGroup A] [AddCommGroup D] {r : ℕ}
    (S : AdditiveStages A) (c : A [⋀^Fin r]→ₗ[ℤ] D)
    (t : StageMulti (D:=D) (fun _ : Fin r => S))
    (ht : ∀ k (x : Fin r → S.level k), (t k).alternatization x = c (fun i => (x i).val))
    (x : Fin r → A) :
    (gluedStageMulti (fun _ : Fin r => S) t).alternatization x = sequenceDiagonal D (c x) := by
  rw [MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply,gluedStageMulti_on,← sequenceMk_unit_smul,← map_sum]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := stage_tuple_eventual (fun _ : Fin r => S) x
  refine ⟨N,fun k hk => ?_⟩
  have h := hN k hk
  let y (i : Fin r) : S.level k := ⟨x i,h i⟩
  change (∑ σ : Equiv.Perm (Fin r),
    Equiv.Perm.sign σ • evaluateStageTuple (fun _ : Fin r => S) t (fun i => x (σ i))) k = c x
  simp only [Finset.sum_apply,Pi.smul_apply]
  have hm : (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ •
      evaluateStageTuple (fun _ : Fin r => S) t (fun i => x (σ i)) k) =
      (t k).alternatization y := by
    rw [MultilinearMap.alternatization_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [evaluateStageTuple_in _ _ _ k (fun i => h (σ i)),MultilinearMap.domDomCongr_apply]
    rfl
  exact hm.trans (ht k y)

theorem divisible_alternation_surjective {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    [DivisibleBy D ℤ] {r : ℕ} (c : A [⋀^Fin r]→ₗ[ℤ] D) :
    ∃ t : MultilinearMap ℤ (fun _ : Fin r => A) D, t.alternatization = c := by
  let b := max (Cardinal.mk A) ℵ₀
  obtain ⟨S,⟨P⟩⟩ := abelian_has_cyclic_stages (le_max_right _ _) (le_max_left _ _ : Cardinal.mk A ≤ b)
  let c' (k : ℕ) : (⨁ j, IntCyclic (P.ord k j)) [⋀^Fin r]→ₗ[ℤ] D :=
    c.compLinearMap ((S.level k).subtype.comp (P.iso k).toAddMonoidHom).toIntLinearMap
  choose t ht using fun k => alternate_cyclic_local (toOrdinalSlots (P.small k)) (P.ord k) (c' k)
  let T : StageMulti (D:=D) (fun _ : Fin r => S) :=
    fun k => (t k).compLinearMap (fun _ => (P.iso k).symm.toAddMonoidHom.toIntLinearMap)
  have hT (k : ℕ) (x : Fin r → S.level k) : (T k).alternatization x = c (fun i => (x i).val) := by
    change ((t k).compLinearMap (fun _ => (P.iso k).symm.toAddMonoidHom.toIntLinearMap)).alternatization x = _
    rw [MultilinearMap.alternatization_compLinearMap,ht k]
    change c (fun i => ((P.iso k) ((P.iso k).symm (x i))).val) = _
    simp only [AddEquiv.apply_symm_apply]
  let Q := (diagonalRetraction D).toIntLinearMap
  refine ⟨Q.compMultilinearMap (gluedStageMulti (fun _ : Fin r => S) T),?_⟩
  rw [LinearMap.compMultilinearMap_alternatization]
  apply AlternatingMap.ext
  intro x
  change diagonalRetraction D ((gluedStageMulti (fun _ : Fin r => S) T).alternatization x) = c x
  rw [staged_alternation S c T hT,diagonalRetraction_of]

#print axioms divisible_alternation_surjective
end
end IU.Root.Ch17.JointGroups
