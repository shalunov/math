import Mixtures1639
import SpectrumBridge1639

/-! A small guest for every Boolean matrix in the actual Cohen spectrum.
The witness to noncommutation and the identity set can vary on pieces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU1638
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B G : Type u} [CompleteBooleanAlgebra B] [Group G]
  {p : B} {V : ℕ → B} {D : EqValue B G}

theorem section_guest (hk : ℵ₀ ≤ κ) (hm : SectionModels p V D)
    (a b : G) (hn : p ⊓ D.eq (a*b) (b*a) = ⊥) (A : Named B 2 κ Bitslot.{u}) :
    ∃ S : Subgroup (Slot κ → B → G), #S ≤ κ ∧ SectionModels p V (D.mix.power S) ∧
    ∃ R C : Slot κ → S, ∀ v : Fin 2 → Slot κ,
      let d := (D.mix.power S).eq (R (v 0) * C (v 1)) (C (v 1) * R (v 0))
      (A v).piece no ≤ d ∧ p ⊓ (A v).piece yes ⊓ d = ⊥ := by
  classical
  choose r hr hr' using fun x y => glue D a 1 ((A (twoRecord x y)).piece yes)
  let c (y z : Slot κ) : B → G := if z = y then (fun _ => b) else 1
  let S := Subgroup.closure (Set.range r ∪ Set.range c)
  have hs : #S ≤ κ := subgroup_closure_card_le hk
    ((mk_union_le _ _).trans ((add_le_add (mk_range_le.trans_eq (mk_ord_toType _))
      (mk_range_le.trans_eq (mk_ord_toType _))).trans_eq (add_eq_self hk)))
  let R (i : Slot κ) : S := ⟨r i,Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)⟩
  let C (j : Slot κ) : S := ⟨c j,Subgroup.subset_closure (Or.inr ⟨j,rfl⟩)⟩
  refine ⟨S,hs,power_models (mix_models hm) S,R,C,fun v => ?_⟩
  let i := v 0
  let j := v 1
  have hr₁ := hr (v 0) (v 1)
  have hr₀ := hr' (v 0) (v 1)
  rw [twoRecord_eta] at hr₁ hr₀
  have hc : c j j = fun _ => b := ite_eq_left rfl
  constructor
  · refine le_iInf fun k => ?_
    change (A v).piece no ≤ D.mix.eq (r i k * c j k) (c j k * r i k)
    by_cases h : k = j
    · subst k
      have hz : (A v).piece no ≤ D.mix.eq (r i j) 1 :=
        (le_compl_iff_disjoint_right.mpr ((A v).apart (show no ≠ yes from by decide))).trans hr₀
      have he := D.mix.commute hz (le_top.trans (D.mix.refl (c j j)).ge)
      rw [one_mul,mul_one,D.mix.refl,inf_top_eq] at he
      exact he.ge.trans inf_le_right
    · rw [show c j k = 1 from ite_eq_right h, mul_one,one_mul,D.mix.refl]
      exact le_top
  · apply bot_unique
    have he := D.mix.commute hr₁ (le_top.trans (D.mix.refl (c j j)).ge)
    rw [hc] at he
    have hd : D.mix.eq ((fun _ => a) * (fun _ => b)) ((fun _ => b) * (fun _ => a)) =
        D.eq (a*b) (b*a) := D.pure _ _
    rw [hd] at he
    rw [inf_assoc]
    refine (inf_le_inf_left _ ?_).trans_eq hn
    refine (inf_le_inf_left _ (iInf_le _ j)).trans ?_
    change (A v).piece yes ⊓ D.mix.eq (r i j * c j j) (c j j * r i j) ≤ D.eq (a*b) (b*a)
    rw [hc]
    exact he.le.trans inf_le_right
end IU1639
