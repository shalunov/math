import UniformLocal1639

/-! The three Boolean minimum values agree exactly with their defining strata, for arbitrary names of equations and both kinds of hosts. -/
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

open IU1631
variable {θ μ ν : Cardinal.{u}} {V : Name B} {t : Bool}

theorem below_forbidden (hm : μ < ν) :
    Disjoint (WleastGroups t κ V μ) (WleastGroups t κ V ν) := by
  have hh : WfamilyGroups t κ V μ ≤ (WlowerGroups t κ V ν)ᶜ := by
    rw [WlowerGroups,compl_compl,allNameSome]
    refine le_iSup_of_le (check (ordPreset μ.ord)) (le_inf ?_ (le_iSup_of_le μ.ord ?_))
    · have e : ordPreset μ.ord ∈ ordPreset ν.ord :=
        ordPreset_mem_exact.mpr (lt_ord.mpr (by rw [card_ord];exact hm))
      rw [check_mem_exact,ite_eq_left e]
      exact le_top
    rw [beq_refl,card_ord,top_inf_eq]
  exact (le_compl_iff_disjoint_right.mp hh).mono
    (inf_le_left.trans inf_le_right) inf_le_right

def ThreeTruth (κ δ θ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (V : Name B) (t : Bool),
    WleastGroups t κ V 1 = (nonabelian κ (readLaws V))ᶜ ∧
    WleastGroups t κ V δ = nonabelian κ (readLaws V) ⊓ (failsTwo κ (readLaws V))ᶜ ∧
    WleastGroups t κ V θ = failsTwo κ (readLaws V)

theorem whole_truth (hk : ℵ₀ ≤ κ) (ht : Order.succ κ < θ)
    (h : SetComparisons κ θ B)
    (mid : ∀ (V : Name B) (t : Bool),
      nonabelian κ (readLaws V) ⊓ (failsTwo κ (readLaws V))ᶜ ≤ WleastGroups t κ V (Order.succ κ)) :
    ThreeTruth κ (Order.succ κ) θ B := by
  intro V t
  obtain ⟨_,ha,_,hf⟩ := h V t
  have hm := mid V t
  let A := nonabelian κ (readLaws V)
  let F := failsTwo κ (readLaws V)
  have h₁ : 1 < Order.succ κ := (one_le_aleph0.trans hk).trans_lt (Order.lt_succ κ)
  have d12 := below_forbidden (V := V) (κ := κ) (t := t) h₁
  have d13 := below_forbidden (V := V) (κ := κ) (t := t) (h₁.trans ht)
  have d23 := below_forbidden (V := V) (κ := κ) (t := t) ht
  refine ⟨le_antisymm ?_ ha,le_antisymm ?_ hm,le_antisymm ?_ hf⟩
  · apply le_compl_iff_disjoint_right.mpr
    change Disjoint _ A
    rw [← sup_inf_inf_compl (x := A) (y := F)]
    exact disjoint_sup_right.mpr ⟨d13.mono_right (inf_le_right.trans hf),d12.mono_right hm⟩
  · exact le_inf (by
      change _ ≤ A
      rw [← compl_compl A]
      exact le_compl_iff_disjoint_right.mpr (d12.symm.mono_right ha))
      (le_compl_iff_disjoint_right.mpr (d23.mono_right hf))
  have hNA : WleastGroups t κ V θ ≤ A := by
    rw [← compl_compl A]
    exact le_compl_iff_disjoint_right.mpr (d13.symm.mono_right ha)
  change _ ≤ F
  rw [← compl_compl F]
  apply le_compl_iff_disjoint_right.mpr
  rw [disjoint_iff]
  exact bot_unique ((le_inf inf_le_left ((inf_le_inf hNA le_rfl).trans hm)).trans_eq
    (disjoint_iff.mp d23.symm))

theorem middle_truth (hk : ℵ₀ < κ) (h : HypothesisA κ)
    (hc : (cardinalCollapseTruth (Order.succ κ) : AddFull κ) = ⊥)
    (V : Name (AddFull κ)) (t : Bool) :
    nonabelian κ (readLaws V) ⊓ (failsTwo κ (readLaws V))ᶜ ≤
      WleastGroups t κ V (Order.succ κ) := by
  apply Wleast_of_local hk.le hc
  intro q hq he
  exact (minimum hk h (readLaws V) (hq.trans_le (le_inf le_rfl (he.trans inf_le_left)))
    (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (he.trans inf_le_right))) t).1

end IU1639.NamedGroup.Middle
