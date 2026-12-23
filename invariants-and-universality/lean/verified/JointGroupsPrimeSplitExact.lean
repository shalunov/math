module
public import JointGroupsPrimeBasisExact
public import JointGroupsCircleTorsionExact
public import JointGroupsIndependentSumExact
public import JointGroupsDivisibleExtendExact
public import JointGroupsFreeSectionExact

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

instance rationalCircleFinsuppDiv (I : Type u) : DivisibleBy (I →₀ RationalCircle) ℤ :=
  divisibleByOfSMulRightSurj _ _ (fun {n} hn w => by
    classical
    let f (x : RationalCircle) := if x = 0 then 0 else DivisibleBy.div x n
    have hf : f 0 = 0 := by simp [f]
    refine ⟨Finsupp.mapRange f hf w,?_⟩
    ext i
    rw [Finsupp.smul_apply,Finsupp.mapRange_apply]
    by_cases hi : w i = 0
    · simp [f,hi]
    · simp [f,hi,DivisibleBy.div_cancel (w i) hn])

theorem prime_bounded_split {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hk : ∀ x : A, (p^(n+1) : ℕ) • x = 0) :
    ∃ (I : Type u) (K : AddSubgroup A),
      Nonempty ((K × (⨁ _ : I, IntCyclic (p^(n+1)))) ≃+ A) ∧
      Cardinal.mk I ≤ Cardinal.mk A ∧ (∀ x : K, (p^n : ℕ) • x = 0) := by
  classical
  obtain ⟨S,hS,hs,hpA⟩ := prime_bounded_high_basis hp n hk
  choose x horder hx using fun i : S => hs i.val i.property
  have hi : Cardinal.mk S ≤ Cardinal.mk A := Cardinal.mk_le_of_injective (f:=x)
    (fun i j e => Subtype.ext ((hx i).symm.trans
      ((congrArg cyclicSubmodule e).trans (hx j))))
  let U := (sSup S).toAddSubgroup
  let m := p^(n+1)
  let E := cyclicSumSubmoduleEquiv hS x hx (fun _ => m) horder
  let F : (⨁ _ : S, IntCyclic m) ≃+ killedBy (S →₀ RationalCircle) m :=
    (directSumComponentEquiv (fun _ : S => circleCyclicEquiv (pow_pos hp.pos _))).trans (killedSumEquiv m)
  let J := E.symm.trans F
  let e : U →+ S →₀ RationalCircle := (killedBy (S →₀ RationalCircle) m).subtype.comp J.toAddMonoidHom
  obtain ⟨v,hv⟩ := divisible_extend_subgroup U e
  have hvK (a : A) : v a ∈ killedBy (S →₀ RationalCircle) m := mem_killedBy.mpr (by
    rw [← map_nsmul]
    exact congrArg v (hk a) |>.trans (map_zero v))
  let r : A →+ U := J.symm.toAddMonoidHom.comp (v.codRestrict _ hvK)
  have hr (z : U) : r z.val = z := by
    change J.symm ⟨v z.val,hvK z.val⟩ = z
    have hj : (⟨v z.val,hvK z.val⟩ : killedBy (S →₀ RationalCircle) m) = J z :=
      Subtype.ext (hv z)
    rw [hj,J.symm_apply_apply]
  let B := splitAbelianQuotient r U.subtype hr
  refine ⟨S,r.ker,⟨(AddEquiv.prodCongr (AddEquiv.refl _) E).trans B⟩,hi,?_⟩
  intro a
  have hp' : (p^n : ℕ) • a.val ∈ U := hpA a.val
  have hzero : r a.val = 0 := AddMonoidHom.mem_ker.mp a.property
  have hh := hr ⟨(p^n : ℕ) • a.val,hp'⟩
  change r ((p^n : ℕ) • a.val) = ⟨(p^n : ℕ) • a.val,hp'⟩ at hh
  rw [map_nsmul,hzero,smul_zero] at hh
  exact Subtype.ext (congrArg (fun z : U => z.val) hh.symm)

#print axioms prime_bounded_split
end
end IU.Root.Ch17.JointGroups
