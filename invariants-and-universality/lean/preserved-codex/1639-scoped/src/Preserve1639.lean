import Names1639
import JointGroupsOliveAddressedExact

/-! §16.3.9. A ccc Boolean algebra preserves guessing by the given
ground ladders. Every club name contains an entire fixed ground ladder
on the Boolean value on which it is club. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Ch17.JointGroups IU1631 IU1632 EastonBV
namespace IU1639
universe u
variable {κ ν : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

def clubTruth (C : IntervalOrdinal κ → B) : B :=
  (⨅ a, ⨆ b : Set.Ioi a, C b.val) ⊓
  (⨅ b : IntervalOrdinal κ, ⨅ _ : Order.IsSuccLimit (b : Ordinal.{u}),
    ((⨅ a : Set.Iio b, ⨆ x : Set.Ioo a.val b, C x.val) ⇨ C b))

theorem ccc_window (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hc : CCC B)
    (a : IntervalOrdinal κ) (C : IntervalOrdinal κ → B)
    (p : B) (ht : p ≤ ⨆ b : Set.Ioi a, C b.val) :
    ∃ z : IntervalOrdinal κ, ∀ b > z, p ≤ ⨆ x : Set.Ioo a b, C x.val := by
  let := Cardinal.noMaxOrder hr.1
  obtain ⟨w,hw⟩ := exists_gt a
  let : Nonempty (Set.Ioi a) := ⟨⟨w,hw⟩⟩
  obtain ⟨s,hs⟩ := Index.select (fun b : Set.Ioi a => C b.val) ht
  obtain ⟨z,hz⟩ := cardinalOrder_bounded_image hr
    ((partition_countable hc s).trans_lt hu) (fun j => j.val.val)
  refine ⟨z, fun b hb => ?_⟩
  calc
    p = p ⊓ (⨆ j, s.piece j) := by rw [s.total,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun j => ?_
      by_cases h : s.piece j = ⊥
      · rw [h,inf_bot_eq]
        exact bot_le
      have hj : j.val < b := (hz ⟨⟨j,h⟩,rfl⟩).trans_lt hb
      exact le_iSup_of_le ⟨j.val,j.property,hj⟩ (hs j)


theorem clubAbove (C : IntervalOrdinal κ → B) (a : IntervalOrdinal κ) :
    clubTruth C ≤ ⨆ b : Set.Ioi a, C b.val := by
  exact (show clubTruth C ≤ ⨅ a, ⨆ b : Set.Ioi a, C b.val from inf_le_left).trans
    (iInf_le _ a)

theorem use_implication {p q r : B} (hi : p ≤ q ⇨ r) (hq : p ≤ q) : p ≤ r :=
  (le_inf le_rfl hq).trans (le_himp_iff.mp hi)

theorem clubAt (C : IntervalOrdinal κ → B) (b : IntervalOrdinal κ)
    (hb : Order.IsSuccLimit (b : Ordinal.{u}))
    (h : ∀ a < b, clubTruth C ≤ ⨆ y : Set.Ioo a b, C y.val) :
    clubTruth C ≤ C b := by
  have hc : clubTruth C ≤ ⨅ b : IntervalOrdinal κ, ⨅ _ : Order.IsSuccLimit (b : Ordinal.{u}),
      ((⨅ a : Set.Iio b, ⨆ x : Set.Ioo a.val b, C x.val) ⇨ C b) := inf_le_right
  apply use_implication (q := ⨅ a : Set.Iio b, ⨆ x : Set.Ioo a.val b, C x.val)
  · exact (hc.trans (iInf_le _ b)).trans (iInf_le _ hb)
  · exact le_iInf fun a => h a.val a.property

theorem preserve_ladder (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hc : CCC B)
    (L : IntervalLadderSystem κ ν) (C : IntervalOrdinal κ → B) :
    ∃ i, clubTruth C ≤ ⨅ x, C (L.ladder i x) := by
  let := Cardinal.noMaxOrder hr.1
  let := cardinalOrder_regular hr
  have hω : Order.cof (IntervalOrdinal κ) ≠ ℵ₀ := by
    rw [Ordinal.cof_toType,hr.cof_ord]
    exact hu.ne'
  choose z hz using fun a => ccc_window hr hu hc a C (clubTruth C)
    (clubAbove C a)
  obtain ⟨i,hi⟩ := L.guesses {b | ∀ a < b, z a < b}
    (IsClub.diag hω fun a => intervalStrictTail_isClub (z a))
  refine ⟨i,le_iInf fun x => ?_⟩
  have hd : ∀ a < L.ladder i x, z a < L.ladder i x := hi ⟨x,rfl⟩
  exact clubAt C _ (L.limit i x) (fun a ha => hz a _ (hd a ha))

theorem preserve_named_ladder (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hc : CCC B)
    (L : IntervalLadderSystem κ ν) (A : Name B) :
    clubTruth (coeff (IntervalOrdinal κ) A) ≤
      ⨆ i, ⨅ x, coeff (IntervalOrdinal κ) A (L.ladder i x) := by
  obtain ⟨i,h⟩ := preserve_ladder hr hu hc L (coeff (IntervalOrdinal κ) A)
  exact le_iSup_of_le i h

end IU1639
