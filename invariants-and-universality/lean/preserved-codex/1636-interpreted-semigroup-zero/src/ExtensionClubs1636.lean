import ExtensionStages1636

/-! Passing from an arbitrary internal club to the exact club value
used in the forcing proof. Closure is only tested at nonempty limits. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 DeltaCount Order
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A} {κ : Cardinal.{0}}

def Club {U : Ultra A} (X C : Obj U) :=
  Sub C X ∧ Cofinal X C ∧ ∀ z ∈ X, Nonzero z → Cofinal z C → z ∈ C

theorem unboundedB (C : Name A) :
    cofB (oname κ.ord) C ≤ ⨅ a : Stage κ, ⨆ j : Set.Ioi a, mem (tag j.val) C := by
  refine le_iInf fun i => ((iInf_le _ (tag i)).trans
    ((le_inf le_rfl (tag_mem i)).trans himp_inf_le)).trans ?_
  refine iSup_le fun x => ?_
  rw [oname,checkedRoster_mem,iSup_inf_eq]
  refine iSup_le fun j => ?_
  by_cases h : i < j
  · exact le_iSup_of_le ⟨j,h⟩ (member inf_le_left (inf_le_right.trans inf_le_right))
  · exact (member' inf_le_left (inf_le_right.trans inf_le_left)).trans ((tag_out h).trans bot_le)

theorem accumB (z : Stage κ) (C : Name A) :
    (⨅ a : Set.Iio z, ⨆ x : {x : Stage κ // a.val < x ∧ x < z}, mem (tag x.val) C) ≤
      cofB (tag z) C := by
  refine le_iInf fun t => le_himp_iff.mpr (bounded (rise_stable _ _) (fun i hi => ?_) inf_le_right)
  refine (inf_le_left.trans (iInf_le _ ⟨i,hi⟩)).trans (iSup_le fun j => ?_)
  exact le_iSup_of_le (tag j.val) (le_inf (tag_in j.property.2) (le_inf (tag_in j.property.1) le_rfl))

theorem club_value (C : Name A) (hc : Club (card U κ) (obj U C)) :
    U.holds (clubTruth (fun j : Stage κ => mem (tag j) C)) := by
  have hr : U.holds (⨅ z : Stage κ, nzB (tag z) ⇨ (cofB (tag z) C ⇨ mem (tag z) C)) := by
    apply (all_stage U κ (Q := fun z => Nonzero z → Cofinal z (obj U C) → z ∈ obj U C)
      ((Stable.any fun x => Stable.has x).imp ((cof_stable C).imp (Stable.inside C))) ?_).mp hc.2.2
    intro x;rw [nz_iff,cof_iff,mem_obj,implies,implies,nzB]
  refine U.meet (U.up (unboundedB C) ((cof_iff U ..).mp hc.2.1))
    (U.up (le_iInf fun z => (iInf_le _ z.val).trans ?_) hr)
  have hz := (tag_limit (A := A) (p := ⊤) (z := z.val)
    (stage_limit_to_ordinal z.property)).trans inf_le_left
  refine ((le_inf le_rfl (le_top.trans hz)).trans himp_inf_le).trans (le_himp_iff.mpr ?_)
  exact (inf_le_inf le_rfl (accumB z.val C)).trans himp_inf_le
end IU.Model1636.Extension
