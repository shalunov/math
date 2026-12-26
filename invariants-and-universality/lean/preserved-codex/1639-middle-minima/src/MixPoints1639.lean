import SectionMaps1639

/-! A selection lemma inside the group of sections. No preservation of arbitrary meets by the selection is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

variable {K : Fiber κ B} {G : Type u} [Group G] {D : EqValue B G}
    {x y z w : G}

theorem same (D : EqValue B G) (x : G) : p ≤ D.eq x x := le_top.trans (D.refl x).ge
theorem flipEq (h : p ≤ D.eq x y) : p ≤ D.eq y x := h.trans_eq (D.symm _ _)
theorem joinEq (h : p ≤ D.eq x y) (k : p ≤ D.eq y z) : p ≤ D.eq x z :=
  (le_inf h k).trans (D.trans _ _ _)
theorem mulEq (h : p ≤ D.eq x y) (k : p ≤ D.eq z w) : p ≤ D.eq (x*z) (y*w) :=
  (le_inf h k).trans (D.mul _ _ _ _)
theorem invEq (h : p ≤ D.eq x y) : p ≤ D.eq x⁻¹ y⁻¹ := h.trans (D.inv _ _)
theorem commEq (h : p ≤ D.eq x y) (k : p ≤ D.eq z w) : p ≤ D.eq ⁅x,z⁆ ⁅y,w⁆ := by
  rw [← project_eq,map_commutatorElement,map_commutatorElement,
    (project_eq p D _ _).mpr h,(project_eq p D _ _).mpr k]

theorem by_pieces (h : ∀ q, ⊥ < q → q ≤ p → ∃ s, ⊥ < s ∧ s ≤ q ∧ s ≤ r) : p ≤ r := by
  by_contra he
  obtain ⟨s,hs,hu,hv⟩ := h _ (positive_difference he) inf_le_left
  exact hs.not_ge ((le_inf hv (hu.trans inf_le_right)).trans_eq inf_compl_eq_bot)

def Dense (p : B) (P : B → Prop) : Prop :=
  ∀ q, ⊥ < q → q ≤ p → ∃ r, ⊥ < r ∧ r ≤ q ∧ P r

theorem pick (K : Fiber κ B) (P : B → K.Point → Prop)
    (downP : ∀ {s t y}, s ≤ t → P t y → P s y) :
    ∃ x : K.Point, ∀ p ≤ K.p, (∀ q, ⊥ < q → q ≤ p → ∃ s, ⊥ < s ∧ s ≤ q ∧
      ∃ y, P s y) → Dense p (fun r => ∃ y, P r y ∧ r ≤ K.congruence.eq x y)
    := by
  let I := {z : B × K.Point // P z.1 z.2}
  let b := ⨆ i : I, i.val.1
  let F (j) := (bᶜ ⊓ (1 : K.Point).val j) ⊔ ⨆ i : I, i.val.1 ⊓ i.val.2.val j
  have h : K.p ≤ ⨆ j, F j := by
    rw [← sup_inf_inf_compl (x := K.p) (y := b)]
    refine sup_le (split_join (show K.p ⊓ b ≤ ⨆ i : I, i.val.1 from inf_le_right)
      fun i _ hr hi => ?_) ?_
    · exact i.val.2.decide (hr.trans inf_le_left) fun j _ hs hj =>
        le_iSup_of_le j (le_sup_of_le_right (le_iSup_of_le i (le_inf (hs.trans hi) hj)))
    exact (1 : K.Point).decide inf_le_left fun j _ hr hj =>
      le_iSup_of_le j (le_sup_of_le_left (le_inf (hr.trans inf_le_right) hj))
  have d (j) : K.p ⊓ F j ≤ K.A.1 j :=
    inf_le_right.trans (sup_le (inf_le_right.trans ((1 : K.Point).typed _))
      (iSup_le fun i => inf_le_right.trans (i.val.2.typed _)))
  obtain ⟨x,hx⟩ := K.select F h d
  refine ⟨x,fun p hp ht q hq hqp => ?_⟩
  have hb : p ≤ b := by
    refine by_pieces fun s hs hsp => ?_
    obtain ⟨u,hu,hup,y,hy⟩ := ht _ hs hsp
    exact ⟨u,hu,hup,le_iSup_of_le (f := fun i : I => i.val.1) ⟨(u,y),hy⟩ le_rfl⟩
  by_contra hn
  apply hq.not_ge
  refine x.decide (hqp.trans hp) fun j t ht hj => ?_
  have hv := le_inf ((ht.trans hqp).trans hb) (hj.trans (hx j))
  unfold F at hv
  rw [inf_sup_left,← inf_assoc,inf_compl_eq_bot,bot_inf_eq,bot_sup_eq] at hv
  refine split_join (hv.trans inf_le_right) fun i u hu hi => ?_
  by_cases he : u = ⊥
  · exact he.le
  exact (hn ⟨u,bot_lt_iff_ne_bot.mpr he,hu.trans ht,i.val.2,
    downP (hi.trans inf_le_left) i.property,Fiber.common (hu.trans hj) (hi.trans inf_le_right)⟩).elim

end IU1639.NamedGroup.Middle
