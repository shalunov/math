module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem divisible_extend_one {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] (S : AddSubgroup A) (f : S →+ D) (x : A) :
    ∃ (T : AddSubgroup A) (hT : S ≤ T) (g : T →+ D),
      x ∈ T ∧ ∀ a : S, g (AddSubgroup.inclusion hT a) = f a := by
  let m := zmultiplesHom A x
  let E : AddSubgroup ℤ := S.comap m
  obtain ⟨n,hn⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (AddSubgroup.isAddCyclic E)
  have hrep (k : E) : ∃ a : ℤ, a • n = k :=
    AddSubgroup.mem_zmultiples_iff.mp (by rw [hn]; trivial)
  let fn : S := ⟨m n,n.property⟩
  have hfen : ∃ d : D, (n : ℤ) • d = f fn := by
    by_cases hz : (n : ℤ) = 0
    · refine ⟨0,?_⟩
      have hz' : fn = 0 := Subtype.ext (by change m (n : ℤ) = 0; rw [hz,map_zero])
      rw [hz',map_zero,smul_zero]
    · exact DivisibleBy.surjective_smul D ℤ hz (f fn)
  obtain ⟨d,hd⟩ := hfen
  have hcalc (k : E) : f ⟨m k,k.property⟩ = (k : ℤ) • d := by
    obtain ⟨a,ha⟩ := hrep k
    subst k
    have hf : (⟨m (↑(a • n) : ℤ),(a • n).property⟩ : S) = a • fn := by
      apply Subtype.ext
      change m (a • (n : ℤ)) = a • m (n : ℤ)
      exact map_zsmul _ _ _
    rw [hf,map_zsmul,← hd,smul_smul]
    rfl
  let P := S.subtype.coprod m
  let Q := f.coprod (zmultiplesHom D d)
  have hinc : S ≤ P.range := fun a ha => ⟨(⟨a,ha⟩,0),by simp [P]⟩
  have hx : x ∈ P.range := ⟨(0,1),by simp [P,m]⟩
  have hk : P.ker ≤ Q.ker := by
    rintro ⟨a,k⟩ h
    have hp : (a : A) + m k = 0 := AddMonoidHom.mem_ker.mp h
    have he : m k = -(a : A) := eq_neg_of_add_eq_zero_right hp
    have hk' : k ∈ E := show m k ∈ S by rw [he]; exact S.neg_mem a.property
    have hs : (⟨m k,hk'⟩ : S) = -a := Subtype.ext he
    exact AddMonoidHom.mem_ker.mpr (by
      change f a + k • d = 0
      rw [← hcalc ⟨k,hk'⟩,hs,map_neg,add_neg_cancel])
  let e := QuotientAddGroup.liftEquiv P.ker P.rangeRestrict_surjective
    (show P.ker = P.rangeRestrict.ker from P.ker_rangeRestrict.symm)
  let g := (QuotientAddGroup.lift P.ker Q hk).comp e.symm.toAddMonoidHom
  have hg (a : S × ℤ) : g (P.rangeRestrict a) = Q a := by
    change QuotientAddGroup.lift P.ker Q hk (e.symm (P.rangeRestrict a)) = Q a
    rw [show P.rangeRestrict a = e (a : _ ⧸ P.ker) from rfl,
      e.symm_apply_apply, QuotientAddGroup.lift_mk]
  refine ⟨P.range,hinc,g,hx,?_⟩
  intro a
  rw [show AddSubgroup.inclusion hinc a = P.rangeRestrict (a,0) by
    apply Subtype.ext
    simp [P]]
  rw [hg]
  simp [Q]

#print axioms divisible_extend_one
end
end IU.Root.Ch17.JointGroups
