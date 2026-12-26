import SectionGroup1639

/-! Section evaluation from arbitrary multiplication tables and the
equation truth value. The tuple split is finite, even for new equations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Fiber
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {q : B}
variable (K : Fiber κ B)

theorem read_one {i : Slot κ} (hp : q ≤ K.p) (ht : q ≤ K.A.2 (i,i,i)) :
    q ≤ (1 : K.Point).val i := by
  refine (1 : K.Point).decide hp fun e _ hs he => ?_
  have hu := K.unit_spec (he.trans (K.unit e)) (hs.trans ((K.support hp ht).trans inf_le_right))
  refine split_join (hu.trans inf_le_right) fun j _ hj h => ?_
  have hq := hj.trans hs
  have hx := K.assoc (hq.trans hp) h (hq.trans ht)
    (hj.trans (hu.trans (inf_le_left.trans inf_le_left)))
  exact split_bit (det ((hq.trans hp).trans K.valid) h hx) fun eq => eq ▸ hj.trans he

theorem ev {n : ℕ} (x : ℕ → K.Point) (v : Fin n → Slot κ) (hp : q ≤ K.p)
    (hv : ∀ i, q ≤ (x i.val).val (v i))
    (w : GroupWord) (z : Slot κ) (hz : q ≤ wordTruth K.A.2 v w z) :
    q ≤ (w.eval x).val z := by
  induction w generalizing q z with
  | one => exact K.read_one hp hz
  | var i =>
    refine split_join hz fun hi _ h he => split_bit he fun eq => ?_
    exact eq.symm ▸ h.trans (hv ⟨i,hi⟩)
  | inv w ih =>
    refine split_join hz fun a _ hs ha => split_join (ha.trans inf_le_right) fun e _ ht he => ?_
    have h := ht.trans hs
    exact K.read_inv (ih (h.trans hp) (fun i => h.trans (hv i)) a
      (ht.trans (ha.trans inf_le_left))) (K.read_one (h.trans hp) (he.trans inf_le_left))
      (he.trans inf_le_right)
  | mul w y ih iy =>
    refine split_join hz fun a _ hs ha => split_join (ha.trans inf_le_right) fun b _ ht hb => ?_
    have h := ht.trans hs
    exact K.evaluate (ih (h.trans hp) (fun i => h.trans (hv i)) a
      (ht.trans (ha.trans inf_le_left))) (iy (h.trans hp) (fun i => h.trans (hv i)) b
      (hb.trans inf_le_left)) (hb.trans inf_le_right)

theorem tuples (n : ℕ) (x : Fin n → K.Point) :
    K.p ≤ ⨆ v : Fin n → Slot κ, ⨅ i, (x i).val (v i) := by
  induction n with
  | zero => exact le_iSup_of_le Fin.elim0 (le_iInf fun i => Fin.elim0 i)
  | succ n ih =>
    refine (x 0).decide le_rfl fun a _ hs ha =>
      split_join (hs.trans (ih (fun i => x i.succ))) fun v _ ht hv => ?_
    refine le_iSup_of_le (Fin.cons a v) (le_iInf fun i => ?_)
    cases i using Fin.cases with
    | zero => exact ht.trans ha
    | succ i => exact hv.trans (iInf_le _ i)

theorem models {R : ℕ → B} (hm : K.p ≤ modelTest R K.A) :
    SectionModels K.p R K.congruence := by
  intro e x
  have ht := (hm.trans inf_le_right).trans (iInf_le _ e)
  let s := K.p ⊓ R (equationCode e)
  have hh := le_himp_iff.mp ht
  have hc : s ≤ K.p := inf_le_left
  refine split_join (hc.trans (K.tuples (equationArity e) (fun i => x i.val))) fun v _ hs hv => ?_
  have hd := down (hs.trans (hh.trans (iInf_le _ v)))
    (le_iInf fun i => (hv.trans (iInf_le _ i)).trans ((x i.val).typed _))
  refine split_join hd fun z _ h hz => ?_
  have hp := (h.trans hs).trans hc
  have hv' (i) := h.trans (hv.trans (iInf_le _ i))
  have ha := K.ev x v hp hv' e.1 z (hz.trans inf_le_left)
  have hb := K.ev x v hp hv' e.2 z (hz.trans inf_le_right)
  refine le_iInf fun i => over fun _ hk hi => ?_
  exact split_bit ((e.1.eval x).only (hk.trans ha) hi) fun eq => eq ▸ hk.trans hb

theorem commute {x y : K.Point} {i j : Slot κ} (hi : q ≤ x.val i) (hj : q ≤ y.val j) :
    q ≤ central K.A i j ↔ q ≤ K.congruence.eq (x*y) (y*x) := by
  constructor
  · intro h
    refine split_join h fun k _ hs hk => ?_
    have ht := K.evaluate (hs.trans hi) (hs.trans hj) (hk.trans inf_le_left)
    have ht' := K.evaluate (hs.trans hj) (hs.trans hi) (hk.trans inf_le_right)
    refine le_iInf fun l => over fun _ hr hl => ?_
    exact split_bit ((x*y).only (hr.trans ht) hl) fun eq => eq ▸ hr.trans ht'
  · intro h
    refine (x*y).decide (hi.trans (x.small i)) fun k _ hs hk => le_iSup_of_le k ?_
    exact le_inf (K.product (hs.trans hi) (hs.trans hj) hk)
      (K.product (hs.trans hj) (hs.trans hi) (K.transports (hs.trans h) hk))

end IU1639.NamedGroup.Fiber
