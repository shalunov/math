import PatchGroups1639
import Extension1639
import AddStages1639

/-! An internal Boolean family covering every guest on its own typing
condition. The index count is the exact last-row upper budget. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

def diagonal (A : Table κ B) : Arrow κ B := fun x a => A.1 x ⊓ bit B (x = a)

theorem diagonal_valid (A : Table κ B) : arrowTest A A (diagonal A) = ⊤ := by
  apply top_unique
  unfold arrowTest diagonal
  refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
  · refine le_iInf fun x => le_iInf fun a => le_himp_iff.mpr ?_
    by_cases h : x = a
    · subst a
      exact le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_left)
    · rw [bit_neg h,inf_bot_eq,inf_bot_eq]
      exact bot_le
  · refine le_iInf fun x => le_himp_iff.mpr (le_iSup_of_le x ?_)
    rw [bit_pos rfl,inf_top_eq]
    exact inf_le_right
  · refine le_iInf fun x => le_iInf fun a => le_iInf fun b => le_himp_iff.mpr ?_
    by_cases ha : x = a
    · subst a
      exact inf_le_right.trans (inf_le_right.trans inf_le_right)
    · simp only [bit_neg ha,inf_bot_eq,bot_inf_eq,bot_le]
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun a => le_himp_iff.mpr ?_
    by_cases hy : y = a
    · subst a
      exact inf_le_right.trans (inf_le_left.trans inf_le_right)
    · simp only [bit_neg hy,inf_bot_eq,bot_le]
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun z =>
      le_iInf fun a => le_iInf fun b => le_iInf fun c => le_himp_iff.mpr ?_
    by_cases ha : x = a
    · by_cases hb : y = b
      · by_cases hc : z = c
        · subst a b c
          exact inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
        · simp only [bit_neg hc,inf_bot_eq,bot_le]
      · simp only [bit_neg hb,inf_bot_eq,bot_inf_eq,bot_le]
    · simp only [bit_neg ha,inf_bot_eq,bot_inf_eq,bot_le]

theorem complete_table (hk : ℵ₀ ≤ κ) (R : ℕ → B) (A : Table κ B) :
    ∃ H : Table κ B, modelTest R H = ⊤ ∧ modelTest R A ≤ arrowTest A H (diagonal A) := by
  obtain ⟨T,hT⟩ := trivial_host hk R
  let p := modelTest R A
  let H := splice p A T
  have ha := left_piece p A T
  have ht := right_piece p A T
  refine ⟨H,top_unique ?_,(ha.target _ _).le le_rfl (le_top.trans (diagonal_valid A).ge)⟩
  rw [← sup_compl_eq_top (x := p)]
  exact sup_le ((ha.model R).le le_rfl le_rfl)
    ((ht.model R).le le_rfl (le_top.trans hT.ge))

theorem all_tables (hk : ℵ₀ ≤ κ) (p : B) (R : ℕ → B) :
    Family true p κ R #(Table κ B) := by
  choose H ht he using complete_table hk R
  refine ⟨Table κ B,H,rfl,fun j => (le_top.trans (ht j).ge).trans inf_le_left,
    fun _ j => le_top.trans (ht j).ge,fun A => ?_⟩
  exact le_iSup_of_le A (le_iSup_of_le (diagonal A) (inf_le_right.trans (he A)))

theorem pos_budget (hk : ℵ₀ ≤ κ) {p : B} (hp : ⊥ < p) {R : ℕ → B}
    {q : Cardinal.{u}} {t : Bool} (h : Family t p κ R q) : 1 ≤ q := by
  obtain ⟨J,H,rfl,_,_,hc⟩ := h
  obtain ⟨T,hT⟩ := trivial_host hk R
  apply Cardinal.one_le_iff_ne_zero.mpr
  apply mk_ne_zero_iff.mpr
  by_contra hJ
  have he : IsEmpty J := not_nonempty_iff.mp hJ
  have ht := hc T
  rw [hT,inf_top_eq,iSup_of_empty] at ht
  exact hp.not_ge ht

omit [CompleteBooleanAlgebra B] in
theorem table_count (hk : ℵ₀ ≤ κ) {θ : Cardinal.{u}} (ht : ℵ₀ ≤ θ)
    (hc : #(Slot κ → B) = θ) : #(Table κ B) = θ := by
  have he : #(Triple κ) = #(Slot κ) := by
    unfold Triple
    rw [mk_prod,mk_prod,lift_id,lift_id,mk_ord_toType,mul_eq_self hk,
      mul_eq_self hk]
  have hh : #(Triple κ → B) = θ := by
    rw [mk_arrow,he,← mk_arrow,hc]
  unfold Table
  rw [mk_prod,lift_id,lift_id,hc,hh,mul_eq_self ht]

theorem cohen_upper (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4) :
    let B := IU1638.AddRO (ℵ_ 3 : Cardinal.{u})
    ∀ (p : B) (R : ℕ → B), Family true p (ℵ_ 2 : Cardinal.{u}) R (ℵ_ 4) := by
  let := add_nontrivial (ℵ_ 3 : Cardinal.{u})
  have h₃ := second_regular.1.trans second_lt_third.le
  have h₄ := second_regular.1.trans second_lt_fourth.le
  have count := (name_counts ch hp hq (add_density h₃) (add_ccc _)).2.2.1
  intro B p R
  rw [← table_count second_regular.1 h₄ count]
  exact all_tables second_regular.1 p R

end IU1639.NamedGroup
