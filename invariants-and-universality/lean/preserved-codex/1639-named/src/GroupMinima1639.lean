import GroupBudgets1639

/-! A lower bound under an arbitrary Boolean condition excludes
every strictly shorter ordinal name. A minimum also witnesses the
size bound and survival of the indicated cardinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing EastonBV EastonBV.Name IU1631 IU1632
namespace IU1639.NamedGroup
universe u
variable {κ μ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {p q : B} {V M H : Name B} {t : Bool}

def WlowerGroups (t : Bool) (κ : Cardinal.{u}) (V : Name B) (μ : Cardinal.{u}) : B :=
  (allNameSome (check (ordPreset μ.ord)) fun d : Name B =>
    ⨆ α : Ordinal.{u}, beq d (check (ordPreset α)) ⊓ WfamilyGroups t κ V α.card)ᶜ

def WleastGroups (t : Bool) (κ : Cardinal.{u}) (V : Name B) (μ : Cardinal.{u}) : B :=
  (cardinalCollapseTruth μ)ᶜ ⊓ WfamilyGroups t κ V μ ⊓ WlowerGroups t κ V μ

theorem Wlower_of_local (h : ∀ q, ⊥ < q → q ≤ p → ∀ τ : Cardinal.{u},
    Family t q κ (readLaws V) τ → μ ≤ τ) : p ≤ WlowerGroups t κ V μ := by
  classical
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  unfold allNameSome
  rw [inf_iSup_eq]
  refine iSup_eq_bot.mpr fun d => ?_
  rw [← inf_assoc,inf_iSup_eq]
  refine iSup_eq_bot.mpr fun α => ?_
  by_contra hn
  have hq := bot_lt_iff_ne_bot.mpr hn
  have hs := h _ hq (inf_le_left.trans inf_le_left) _
    (Wlists (inf_le_right.trans inf_le_right))
  have he : p ⊓ mem d (check (ordPreset μ.ord)) ⊓ (beq d (check (ordPreset α)) ⊓
      WfamilyGroups t κ V α.card) ≤ mem (check (ordPreset α)) (check (ordPreset μ.ord)) :=
    (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)).trans
    (mem_congr_item d (check (ordPreset α) : Name B) (check (ordPreset μ.ord)))
  have he' : ¬ordPreset α ∈ ordPreset μ.ord :=
    fun e => hs.not_gt (lt_ord.mp (ordPreset_mem_exact.mp e))
  rw [check_mem_exact,ite_eq_right he'] at he
  exact hq.not_ge he

theorem Wleast_of_local (hk : ℵ₀ ≤ κ) (hc : (cardinalCollapseTruth μ : B) = ⊥)
    (h : ∀ q, ⊥ < q → q ≤ p → IsLeast {τ | Family t q κ (readLaws V) τ} μ) :
    p ≤ WleastGroups t κ V μ := by
  by_cases hp : p = ⊥
  · exact hp.le.trans bot_le
  exact le_inf (le_inf (by rw [hc,compl_bot];exact le_top)
    ((Wfamily_iff hk).mpr (h _ (bot_lt_iff_ne_bot.mpr hp) le_rfl).1))
    (Wlower_of_local fun q hq he _ hf => (h _ hq he).2 hf)

def SetComparisons (κ θ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (V : Name B) (t : Bool),
    WfamilyGroups t κ V θ = ⊤ ∧
    (nonabelian κ (readLaws V))ᶜ ≤ WleastGroups t κ V 1 ∧
    nonabelian κ (readLaws V) ≤ WlowerGroups t κ V (Order.succ κ) ∧
    failsTwo κ (readLaws V) ≤ WleastGroups t κ V θ

end IU1639.NamedGroup
