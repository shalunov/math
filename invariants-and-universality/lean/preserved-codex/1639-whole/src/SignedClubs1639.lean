import ProductProtection1639

/-! Closure points of two-variable names over the signed forcing.
A descending ω-sequence bounds the next window of the name. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

open Set

def closedAt {B : Type} [CompleteBooleanAlgebra B] (f : Tag → Tag → Index B Tag)
    (z : Tag) : B :=
  ⨅ i : Iio z, ⨅ j : Iio z, ⨆ x : Iio z, (f i.val j.val).piece x.val

theorem step_closure (hp : Protects P Tag ℵ₁) (f : Tag → Tag → Index (PosetRO P) Tag)
    (p : P) (x : Tag) :
    ∃ q ≤ p, ∃ z > x, ∀ i j : Iio x, condition q ≤
      ⨆ v : Iio z, (f i.val j.val).piece v.val := by
  let : NoMaxOrder Tag := Cardinal.noMaxOrder second_regular.aleph0_le
  have hs : #(Iio x) ≤ ℵ₁ :=
    Order.le_of_lt_succ ((cardinalOrder_Iio_lt x).trans_eq succ_one.symm)
  obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hp
    (IU1635.prod_bound aleph0_lt_aleph_one.le hs hs)
    (fun i => (f i.1.val i.2.val).piece) p (fun _ => Index.total _)
  obtain ⟨z,hz⟩ := exists_gt (max x b)
  refine ⟨q,hq,z,(le_max_left _ _).trans_lt hz,fun i j =>
    (hb (i,j)).trans (iSup_le fun v => ?_)⟩
  exact le_iSup_of_le ⟨v.val,v.property.trans_lt ((le_max_right _ _).trans_lt hz)⟩ le_rfl

theorem above_closure (hp : Protects P Tag ℵ₁) (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (f : Tag → Tag → Index (PosetRO P) Tag) (p : P) (x : Tag) :
    ∃ q ≤ p, ∃ z > x, condition q ≤ closedAt f z := by
  choose u hu b hb hw using step_closure hp f
  let seq : ℕ → P × Tag := Nat.rec (p,x) fun _ a => (u a.1 a.2,b a.1 a.2)
  have hd : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le (fun n => hu _ _)
  have hi (n : ℕ) : (seq n).2 < (seq (n+1)).2 := hb _ _
  obtain ⟨q,hq,hall⟩ := lowerBound_below_wellOrder cl (mk_nat.trans_lt aleph0_lt_aleph_one)
    _ hd (fun n => (hd (Nat.zero_le n) : (seq n).1 ≤ p))
  let a (n : ℕ) := (seq n).2
  obtain ⟨z,hz,hm⟩ := wellFounded_lt.has_min (upperBounds (range a))
    (cardinalOrder_bounded_image second_regular (mk_nat.trans_lt
      (aleph0_lt_aleph_one.trans first_lt_second)) a)
  have hu' (n : ℕ) : a n < z := (hi n).trans_le (hz (mem_range_self (n+1)))
  refine ⟨q,hq,z,hu' 0,le_iInf fun i => le_iInf fun j => ?_⟩
  have ht : ∃ n, max i.val j.val < a n := by
    by_contra! hn
    apply hm _ _ (max_lt i.property j.property)
    rintro _ ⟨n,rfl⟩
    exact hn n
  obtain ⟨n,hn⟩ := ht
  have h := hw (seq n).1 (a n) ⟨i.val,(le_max_left _ _).trans_lt hn⟩
    ⟨j.val,(le_max_right _ _).trans_lt hn⟩
  refine ((condition_mono (hall (n+1))).trans h).trans (iSup_le fun v => ?_)
  exact le_iSup_of_le ⟨v.val,lt_trans v.property (hu' (n+1))⟩ le_rfl

theorem closure_club (hp : Protects P Tag ℵ₁) (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (f : Tag → Tag → Index (PosetRO P) Tag) :
    IU.Model1636.clubTruth (closedAt f) = ⊤ := by
  apply top_unique
  refine le_inf (le_iInf fun x => ?_) (le_iInf fun z => ?_)
  · apply le_of_positive_dense
    intro p _
    obtain ⟨q,hq,z,hz,h⟩ := above_closure hp cl f p x
    exact ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le ⟨z,hz⟩ h)⟩
  apply le_himp_iff.mpr
  refine le_iInf fun i => le_iInf fun j => ?_
  let v : Iio z.val := ⟨max i.val j.val,mem_Iio.mpr (max_lt i.property j.property)⟩
  apply (inf_le_right.trans (iInf_le _ v)).trans
  refine iSup_le fun w => ?_
  let x : Iio w.val := ⟨i.val,(le_max_left _ _).trans_lt w.property.1⟩
  let y : Iio w.val := ⟨j.val,(le_max_right _ _).trans_lt w.property.1⟩
  exact iInf_le_of_le x (iInf_le_of_le y (iSup_le fun b =>
    le_iSup_of_le ⟨b.val,lt_trans b.property w.property.2⟩ le_rfl))

theorem guess_closure (hp : Protects P Tag ℵ₁) (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    {L : IntervalLadderSystem K ℵ₁} (hg : GuessTruth (PosetRO P) L)
    (f : Tag → Tag → Index (PosetRO P) Tag) :
    ⊤ ≤ ⨆ i, ⨅ j, closedAt f (L.ladder i j) := by
  let a := ordLabel K.ord
  let C : Name (PosetRO P) := .sup Tag (fun i => check (a i)) (closedAt f)
  have he : (fun z => mem (check (a z)) C) = closedAt f :=
    funext (ground_indicator_read a (ordLabel_inj _) _)
  have h : IU.Model1636.clubTruth (fun z => mem (check (a z)) C) ≤
      ⨆ i, ⨅ j, mem (check (a (L.ladder i j))) C := hg C
  rw [he,closure_club hp cl] at h
  exact h.trans (iSup_mono fun i => iInf_mono fun j => (congrFun he _).le)

end IU1639.NamedGroup.Successive
