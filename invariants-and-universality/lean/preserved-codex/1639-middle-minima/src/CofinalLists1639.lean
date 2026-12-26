import NamedEntry1639

/-! Assembly along the actual chain of Add subalgebras. One table per
stage is chosen in advance and is allowed to depend on the identity name. -/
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
def atStage (R : ℕ → B) (A : Table κ B) : Prop :=
  modelTest R A = ⊤ ∧ ∀ D : Table κ B,
    modelTest R D ⊓ modelTest (twoCode B) D ≤ ⨆ F, arrowTest D A F

theorem assemble (hk : ℵ₀ ≤ κ) (R : ℕ → AddFull κ)
    (h : ∀ (i : Stage κ) (W : ℕ → AddStage i), addStageMap i ∘ W = R →
      ∃ A : Table κ (AddStage i), atStage W A) :
    ∃ L : Stage κ → Table κ (AddFull κ), (∀ i, modelTest R (L i) = ⊤) ∧
      ∀ D : Table κ (AddFull κ), ∃ j, ∀ i ≥ j,
        modelTest R D ⊓ modelTest (twoCode _) D ≤ ⨆ F, arrowTest D (L i) F := by
  classical
  have hh (i : Stage κ) : ∃ A : Table κ (AddFull κ), modelTest R A = ⊤ ∧
      ∀ (W : ℕ → AddStage i), addStageMap i ∘ W = R →
      ∀ D : Table κ (AddStage i), modelTest R (push (addStageMap i) D) ⊓
        modelTest (twoCode _) (push (addStageMap i) D) ≤
        ⨆ F, arrowTest (push (addStageMap i) D) A F := by
    by_cases hw : ∃ W : ℕ → AddStage i, addStageMap i ∘ W = R
    · obtain ⟨W,hW⟩ := hw
      obtain ⟨A,ha,hc⟩ := h i W hW
      refine ⟨push (addStageMap i) A,?_,fun _ _ D => ?_⟩
      · rw [← hW,← map_model,ha,map_top]
      have ht : addStageMap i ∘ twoCode (AddStage i) = twoCode (AddFull κ) :=
        funext fun _ => map_bit _ _
      have hm := (stage_order (i := i) _ _).mpr (hc D)
      rw [map_inf,map_model,map_model,hW,ht,map_iSup] at hm
      refine hm.trans (iSup_le fun f => ?_)
      rw [map_arrow]
      exact le_iSup _ _
    obtain ⟨T,ht⟩ := trivial_host hk R
    exact ⟨T,ht,fun W he => (hw ⟨W,he⟩).elim⟩
  choose L hm hl using hh
  refine ⟨L,hm,fun D => ?_⟩
  obtain ⟨j,hj⟩ := eventual_graphs hk ⊤ R D D (diagonal D)
  refine ⟨j,fun i hi => ?_⟩
  obtain ⟨_,W,A,_,_,_,he,hA,_⟩ := hj i hi
  rw [← hA]
  exact hl i W he A

theorem cover_at (hk : ℵ₀ ≤ κ) (R : ℕ → AddFull κ)
    (h : ∀ (i : Stage κ) (W : ℕ → AddStage i), addStageMap i ∘ W = R →
      ∃ A : Table κ (AddStage i), atStage W A)
    {p : AddFull κ} (ht : p ⊓ failsTwo κ R = ⊥) (t : Bool) :
    Family t p κ R (Order.succ κ) := by
  obtain ⟨L,hl,hc⟩ := assemble hk R h
  refine ⟨Stage κ,L,mk_ord_toType _,fun i => (le_top.trans (hl i).ge).trans inf_le_left,
    fun _ i => le_top.trans (hl i).ge, fun A => ?_⟩
  obtain ⟨j,hj⟩ := hc A
  refine le_iSup_of_le j ((le_inf inf_le_right ?_).trans (hj j le_rfl))
  by_contra he
  have hpos := positive_difference he
  apply hpos.not_ge
  refine le_trans ?_ ht.le
  exact le_inf (inf_le_left.trans inf_le_left)
    (le_iSup_of_le A (le_inf (inf_le_left.trans inf_le_right) inf_le_right))

end IU1639.NamedGroup.Middle
