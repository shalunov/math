module
public import IUGroupBase

/-! Finite quotients separating a sequence modulo finite support. -/

@[expose] public section

namespace IU.Root.Ch17.JointGroups.Boundary

open Filter

universe u

theorem exists_eventual_sep {E : Set (GroupWord × GroupWord)} (h : AllRF.{u} E)
    {G : ℕ → Type u} [∀ i, Group (G i)] (hm : ∀ i, GroupModels E (G i))
    (x : ∀ i, G i) (hx : ∀ i, x i ≠ 1) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (f : (∀ i, G i) →* Q),
      f x ≠ 1 ∧ ∀ a b : (∀ i, G i), (∀ᶠ i in atTop, a i = b i) → f a = f b := by
  let S : Subgroup (∀ i, G i) :=
    { carrier := {a | ∀ᶠ i in atTop, a i = 1}
      one_mem' := Eventually.of_forall fun _ => rfl
      mul_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun i hi => by
        simp only [Pi.mul_apply, hi.1, hi.2, mul_one]
      inv_mem' := fun {a} ha => Eventually.mono ha fun i hi => by
        simp only [Pi.inv_apply, hi, inv_one] }
  have : S.Normal := ⟨fun a ha b => Eventually.mono ha fun i hi => by
    simp only [Pi.mul_apply, Pi.inv_apply, hi, mul_one, mul_inv_cancel]⟩
  let q := QuotientGroup.mk' S
  have hxq : q x ≠ 1 := by
    intro he
    have hev : ∀ᶠ i in atTop, x i = 1 := (QuotientGroup.eq_one_iff x).mp he
    obtain ⟨i, hi⟩ := hev.exists
    exact hx i hi
  have := h _ ((GroupModels.pi hm).of_surjective q (QuotientGroup.mk'_surjective S))
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (q x) hxq
  refine ⟨_, inferInstance, inferInstance, (QuotientGroup.mk' N.toSubgroup).comp q,
    fun he => hN ((QuotientGroup.eq_one_iff (q x)).mp he), ?_⟩
  intro a b hab
  apply congrArg (QuotientGroup.mk' N.toSubgroup)
  apply QuotientGroup.eq.mpr
  exact hab.mono fun i hi => by simp only [Pi.mul_apply, Pi.inv_apply, hi, inv_mul_cancel]

end IU.Root.Ch17.JointGroups.Boundary
