import UniformLocal1639

/-! A cofinal family of actual bounded-stage tables witnessing the upper bound. Every entry is the push of a receiver at its indicated stage. -/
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

def StageList (κ : Cardinal.{u}) (R : ℕ → AddFull κ) : Prop :=
  ∃ L : Stage κ → Table κ (AddFull κ), #(Stage κ) = Order.succ κ ∧
    (∀ i, ∃ k ≥ i, ∃ (W : ℕ → AddStage k) (A : Table κ (AddStage k)),
      addStageMap k ∘ W = R ∧ atStage W A ∧ push (addStageMap k) A = L i) ∧
    (∀ i, modelTest R (L i) = ⊤) ∧
    (∀ D : Table κ (AddFull κ), ∃ j, ∀ i ≥ j,
      modelTest R D ⊓ modelTest (twoCode _) D ≤ ⨆ F, arrowTest D (L i) F) ∧
    (∀ p : AddFull κ, p ⊓ failsTwo κ R = ⊥ → Covers p κ R L)

theorem stage_list (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (R : ℕ → AddFull κ) :
    StageList κ R := by
  obtain ⟨D,_⟩ := trivial_host hk R
  obtain ⟨j,hj⟩ := eventual_graphs hk ⊤ R D D (diagonal D)
  let k (i) := max j i
  have pickW (i) : ∃ W : ℕ → AddStage (k i), addStageMap (k i) ∘ W = R := by
    obtain ⟨_,W,_,_,_,_,he,_⟩ := hj (k i) (le_max_left _ _)
    exact ⟨W,he⟩
  choose W hw using pickW
  choose A ha using fun i => bounded_stage hk h (k i) (W i)
  let L (i) := push (addStageMap (k i)) (A i)
  have eventual (E : Table κ (AddFull κ)) :
      ∃ b, ∀ i ≥ b, modelTest R E ⊓ modelTest (twoCode _) E ≤ ⨆ F, arrowTest E (L i) F := by
    obtain ⟨b,hb⟩ := eventual_graphs hk ⊤ R E E (diagonal E)
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨_,_,X,_,_,_,_,hX,_⟩ := hb (k i) (hi.trans (le_max_right _ _))
    have ht : addStageMap (k i) ∘ twoCode (AddStage (k i)) = twoCode (AddFull κ) :=
      funext fun _ => map_bit _ _
    have he := (stage_order (i := k i) _ _).mpr ((ha i).2 X)
    rw [map_inf,map_model,map_model,hw,hX,ht,map_iSup] at he
    refine he.trans (iSup_le fun F => ?_)
    rw [map_arrow,hX]
    exact le_iSup (arrowTest E (L i)) (fun x a => addStageMap (k i) (F x a))
  refine ⟨L,mk_ord_toType _,fun i => ⟨k i,le_max_right _ _,W i,A i,hw i,ha i,rfl⟩,
    fun i => ?_,eventual,fun p ht E => ?_⟩
  · have he := map_model (addStageMap (k i)) (W i) (A i)
    rw [hw,(ha i).1,map_top] at he
    exact he.symm
  obtain ⟨b,hb⟩ := eventual E
  refine le_iSup_of_le b ((le_inf inf_le_right ?_).trans (hb b le_rfl))
  by_contra hn
  apply (positive_difference hn).not_ge
  refine le_trans ?_ ht.le
  exact le_inf (inf_le_left.trans inf_le_left)
    (le_iSup_of_le E (le_inf (inf_le_left.trans inf_le_right) inf_le_right))

end IU1639.NamedGroup.Middle
