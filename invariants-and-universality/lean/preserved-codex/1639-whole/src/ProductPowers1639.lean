import ProductTruth1639

/-! Enumerate named subsets by local agreement. A proposed short
enumeration would place too many pairwise separated names into one
fiber, contrary to the product chain condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU1631
variable {X B : Type} [CompleteBooleanAlgebra B] {θ : Cardinal.{0}}

theorem same_asSet (v w : X → B) :
    finalSameBits v w = beq (asSet v) (asSet w) := by
  have h (a b : X → B) (p : B) (he : ∀ i, p ≤ a i ⇨ b i) :
      p ≤ sub (asSet a) (asSet b) := by
    change p ≤ ⨅ i : X, a i ⇨ coeff X (asSet b) i
    rw [asSet_read]
    exact le_iInf he
  apply le_antisymm
  · apply le_trans _ (beq_iff _ _).ge
    exact le_inf (h v w _ fun i => (iInf_le _ i).trans inf_le_left)
      (h w v _ fun i => (iInf_le _ i).trans inf_le_right)
  exact le_iInf fun i => le_inf (le_himp_iff.mpr (subset_entry v w i))
    (le_himp_iff.mpr (by rw [beq_symm]; exact subset_entry w v i))

def Lists (B X : Type) [CompleteBooleanAlgebra B] (θ : Cardinal.{0}) : Prop :=
  ∃ v : Slot θ → X → B, ∀ x : X → B, ⊤ ≤ ⨆ i, finalSameBits x (v i)

theorem of_count (h : #(X → B) ≤ θ) : Lists B X θ := by
  let e := toOrdinalSlots h
  refine ⟨Function.invFun e,fun x => le_iSup_of_le (e x) ?_⟩
  rw [Function.leftInverse_invFun e.injective x,same_asSet,beq_refl]

theorem power_exact (hk : K < θ) (hc : Thin K B)
    (hu : Lists B X θ) (hl : Separated B X θ) : ExactPower B X θ := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨a,ha⟩ := hl
  obtain ⟨j⟩ := slot_nonempty (second_regular.1.trans hk.le)
  let P := namedFamilyValues (fun i => asSet (v i))
  have hp (A : Name B) : mem A P = sub A (check (roster X)) := by
    unfold P
    rw [range_mem]
    apply le_antisymm (iSup_le fun _ => named_subset (asSet_typed _))
    have h := le_inf (asSet_at (X := X) (A := A) le_rfl)
      (le_top.trans (hv (coeff X A)))
    rw [inf_iSup_eq] at h
    refine h.trans (iSup_le fun i => le_iSup_of_le i ?_)
    rw [same_asSet]
    exact beq_trans _ _ _
  refine ⟨P,hp,range_small _ j,fun μ hμ => ?_⟩
  by_contra hn
  let p := Raw.smallValue P μ
  have hpos : ⊥ < p := bot_lt_iff_ne_bot.mpr hn
  obtain ⟨e,_,he⟩ := Raw.enumerate hpos (show p ≤ Raw.smallValue P μ from le_rfl)
  have h (i : Slot θ) : p ≤ ⨆ j, beq (asSet (a i)) (e j) := by
    have t := he (asSet (a i))
    rwa [hp,asSet_typed,inf_top_eq] at t
  choose f hf using fun i => positivePiece hpos (h i)
  have ht : Thin (max K μ) B := fun s hs => (hc s hs).trans (le_max_left _ _)
  have hb := thin_fibers (second_regular.1.trans (le_max_left K μ)) ht f
    ((mk_ord_toType _).le.trans (le_max_right _ _)) _ hf (by
      intro i k hfk hij
      by_contra hik
      apply hij.not_ge
      have hs := ha i k hik
      rw [same_asSet] at hs
      refine (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans ?_
      rw [hfk,beq_symm (asSet (a k)) (e (f k))]
      exact (beq_trans _ _ _).trans_eq hs)
  rw [mk_ord_toType] at hb
  exact (max_lt hk hμ).not_ge hb

end IU1639.NamedGroup.Successive
