import Descent1631

/-! §16.3.1. Boolean values of lists of variable ordinal length, the
least length as an actual cardinal, and the unrepresentable case. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631.System
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ μ : Cardinal.{u}}
  {τ : Ordinal.{u}} {S : System.{u}}

theorem transfer (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    {p : B} (hp : ⊥ < p) :
    p ≤ S.listTruth B κ τ ↔ S.ground κ τ :=
  ⟨descent hκ h hp, fun hg => le_top.trans (ascent hκ h hg).ge⟩

theorem negative (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    (hn : ¬ S.ground κ τ) : S.listTruth B κ τ = ⊥ := by
  apply bot_unique
  by_contra ne
  exact hn (descent hκ h (lt_of_le_not_ge bot_le ne) le_rfl)

theorem number_eq (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    {p : B} (hp : ⊥ < p) :
    S.extensionNumber κ p = S.v κ :=
  congrArg number (funext fun _ => propext (transfer hκ h hp))

/-- Vary the length on Boolean pieces. At a name for a checked ordinal τ,
this agrees exactly with the quantification over lists indexed by τ. -/
def atLength (S : System.{u}) (κ : Cardinal.{u}) (J : Name B) : B :=
  ⨆ τ : Ordinal.{u}, beq J (check (ordPreset τ)) ⊓ S.listTruth B κ τ

theorem length_congr (S : System.{u}) (κ : Cardinal.{u}) (J K : Name B) :
    beq J K ⊓ S.atLength κ J ≤ S.atLength κ K := by
  unfold atLength
  rw [inf_iSup_eq, beq_symm J K]
  exact iSup_mono fun τ => le_inf
    ((inf_le_inf_left _ inf_le_left).trans (beq_trans _ _ _))
    (inf_le_right.trans inf_le_right)

theorem length_checked (S : System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u}) :
    S.atLength κ (check (ordPreset τ) : Name B) = S.listTruth B κ τ := by
  classical
  apply le_antisymm
  · refine iSup_le fun ν => ?_
    rcases eq_or_ne τ ν with rfl | ne
    · exact inf_le_right
    rw [check_beq, ite_eq_right (fun e => ne (ordPreset_inj e)), bot_inf_eq]
    exact bot_le
  · exact le_iSup_of_le τ (by rw [beq_refl,top_inf_eq])

/-- Truth value of the assertion that μ is still a cardinal and is
the least covering length. All shorter ordinal *names* are tested. -/
def leastTruth (S : System.{u}) (B : Type u) [CompleteBooleanAlgebra B]
    (κ μ : Cardinal.{u}) : B :=
  (cardinalCollapseTruth μ)ᶜ ⊓
    S.atLength κ (check (ordPreset μ.ord)) ⊓
    (allNameSome (check (ordPreset μ.ord)) (S.atLength κ))ᶜ

theorem least_top (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    (hv : S.v κ = ↑μ) : S.leastTruth B κ μ = ⊤ := by
  have hμ : (cardinalCollapseTruth μ : B) = ⊥ := by
    rcases v_gap hκ hv with e | hgt
    · rw [e, one_preserved]
    · exact preserved hκ h μ hgt.le
  obtain ⟨hcov,hmin⟩ := v_spec hv
  have hn : allNameSome (check (ordPreset μ.ord) : Name B) (S.atLength κ) = ⊥ := by
    rw [allNameSome_checkOrdinal _ _ (S.length_congr κ)]
    refine iSup_eq_bot.mpr fun i => ?_
    rw [ordLabel, length_checked]
    exact negative hκ h (hmin _ i.toOrd.property)
  unfold leastTruth
  rw [hμ, length_checked, ascent hκ h hcov, hn, compl_bot, inf_idem, inf_idem]

theorem infinity (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    (hv : S.v κ = ⊤) :
    (∃ a : S.Target κ, (∀ F, ¬ represents F a) ∧
      ∀ τ, S.individual κ τ (groundArray B a) = ⊥) ∧
    (∀ τ, S.listTruth B κ τ = ⊥) ∧ (∀ J : Name B, S.atLength κ J = ⊥) := by
  have imp := v_top.mp hv
  have hn (τ : Ordinal.{u}) : S.listTruth B κ τ = ⊥ :=
    negative hκ h (fun hg => impossible_iff.mp imp ⟨_,ground_card hg⟩)
  obtain ⟨a,ha⟩ := imp
  refine ⟨⟨a,ha,individual_bot hκ h ha⟩,hn,fun J => iSup_eq_bot.mpr fun τ => ?_⟩
  rw [hn, inf_bot_eq]

end IU1631.System

#print axioms IU1631.System.transfer
#print axioms IU1631.System.number_eq
#print axioms IU1631.System.least_top
#print axioms IU1631.System.infinity
