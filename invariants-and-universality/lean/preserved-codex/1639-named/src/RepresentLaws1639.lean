import Representatives1639

/-! A Boolean congruence presentation preserves every named law in the
original finite word tester. No truth value of a law need be decided. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Roster
universe u
variable {κ : Cardinal.{u}} {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p : B} (U : Roster κ B S)

theorem word {n : ℕ} (v : Fin n → Slot κ) (hv : ∀ i, p ≤ U.live (v i))
    (w : GroupWord) (hw : arity w ≤ n) (z : Slot κ)
    (hz : p ≤ U.atLabel (w.eval (extendTuple (U.l ∘ v))) z) : p ≤ wordTruth U.A.2 v w z := by
  induction w generalizing p z with
  | one =>
    change p ≤ U.atLabel 1 z at hz
    exact U.product hz hz (by rw [one_mul];exact hz)
  | var i =>
    have h : i < n := hw
    simp only [GroupWord.eval,extendTuple,dite_eq_left h,Function.comp_apply] at hz
    exact le_iSup_of_le h (U.point hz (U.canonical (hv _)))
  | inv w ih =>
    let x := w.eval (extendTuple (U.l ∘ v))
    refine U.choose_label x fun a q hq ha => le_iSup_of_le a
      (le_inf (ih (fun i => hq.trans (hv i)) hw a ha) ?_)
    refine U.choose_label 1 fun e r hr he => le_iSup_of_le e
      (le_inf (U.product he he (by rw [one_mul];exact he)) ?_)
    have h : r ≤ U.atLabel x⁻¹ z := (hr.trans hq).trans hz
    exact U.product (hr.trans ha) h (by rw [mul_inv_cancel];exact he)
  | mul w y ih iy =>
    obtain ⟨hw,hy⟩ := max_le_iff.mp (show max (arity w) (arity y) ≤ n from hw)
    refine U.choose_label (w.eval (extendTuple (U.l ∘ v))) fun a _ hq ha =>
      le_iSup_of_le a (le_inf (ih (fun i => hq.trans (hv i)) hw a ha) ?_)
    refine U.choose_label (y.eval (extendTuple (U.l ∘ v))) fun b _ hr hb =>
      le_iSup_of_le b (le_inf (iy (fun i => (hr.trans hq).trans (hv i)) hy b hb) ?_)
    exact U.product (hr.trans ha) hb ((hr.trans hq).trans hz)

theorem model {R : ℕ → B} (hm : SectionModels p R U.D) : p ≤ modelTest R U.A := by
  refine le_inf (le_top.trans U.group.ge) (le_iInf fun e => over fun q hq hr =>
    le_iInf fun v => over fun s hs h => ?_)
  have he := (le_inf (hs.trans hq) (hs.trans hr)).trans (hm e (extendTuple (U.l ∘ v)))
  refine U.choose_label (e.1.eval (extendTuple (U.l ∘ v))) fun z t ht hz => le_iSup_of_le z ?_
  have hv (i) : t ≤ U.live (v i) := (ht.trans h).trans (iInf_le _ i)
  exact le_inf (U.word v hv e.1 (le_max_left _ _) z hz)
    (U.word v hv e.2 (le_max_right _ _) z (le_inf (hz.trans inf_le_left)
      (U.step (U.back (ht.trans he)) (hz.trans inf_le_right))))

end IU1639.NamedGroup.Roster
