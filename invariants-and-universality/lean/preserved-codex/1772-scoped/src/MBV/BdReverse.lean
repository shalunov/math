import MBV.BdVerified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace MixedBV.Wood
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- Give each possible host neighbor a different row of the guest's
exact degree enumeration. Empty rows outside the support cost nothing. -/
theorem reverse_support {G H : BooleanSimpleGraph B V} {x i : V} {d : B}
    {b : Cardinal.{u}} (hd : d ≤ degreePart (G.bit x) b)
    (small : #{j | d ⊓ H.bit i j ≠ ⊥} ≤ b) : ReverseNeighbors d G H x i := by
  let A := {j | d ⊓ H.bit i j ≠ ⊥}
  let T := DeltaCount.Stage b
  obtain ⟨e⟩ := (Cardinal.le_def A T).mp (small.trans_eq (mk_ord_toType _).symm)
  obtain ⟨F,single,once,row,col⟩ := exact_enumeration (D := G.bit x) (r := b) (c := d)
    (hd.trans inf_le_left) (fun a ha => (degreePart_least (G.bit x) b a ha).mono_left hd)
  let g (j y : V) := if h : j ∈ A then F (e ⟨j,h⟩) y else ⊥
  refine ⟨g,?_,?_,?_⟩
  · intro j
    by_cases h : j ∈ A
    · apply inf_le_of_left_le
      apply (row (e ⟨j,h⟩)).ge.trans
      apply iSup_mono
      intro y
      have live := (le_iSup (fun k => F k y) (e ⟨j,h⟩)).trans
        ((col y).le.trans inf_le_right)
      exact le_inf (by simp only [g,dite_eq_left h,le_refl]) live
    have z : d ⊓ H.bit i j = ⊥ := by_contra h
    exact z.le.trans bot_le
  · intro j k y ne
    apply bot_unique
    apply (inf_le_inf inf_le_right le_rfl).trans
    apply disjoint_iff_inf_le.mp
    unfold g
    split_ifs with hj hk
    · exact once y _ _ (fun he => ne (congrArg Subtype.val (e.injective he)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · intro j y z ne
    apply bot_unique
    apply (inf_le_inf inf_le_right le_rfl).trans
    apply disjoint_iff_inf_le.mp
    unfold g
    split
    · exact single _ y z ne
    exact disjoint_bot_left

/-- Mix local reverse assignments over the checked maximal antichain.
Outside c the empty assignment suffices. -/
theorem reverse_dense {G H : BooleanSimpleGraph B V} {x i : V} {c : B}
    (dense : ∀ p : P, condition p ≤ c → ∃ q ≤ p, ReverseNeighbors (condition q) G H x i) :
    ReverseNeighbors c G H x i := by
  let D (q : P) := ReverseNeighbors (condition q ⊓ c) G H x i
  have full (p : P) : ∃ q ≤ p, D q := by
    let piece : Bool → B := fun t => if t then c else cᶜ
    have cov : ⊤ ≤ ⨆ t, piece t := (sup_compl_eq_top (x := c)).ge.trans
      (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl))
    obtain ⟨s,hs,(_|_),h⟩ := condition_choose (p := p) (le_top.trans cov)
    · refine ⟨s,hs,?_⟩
      have z : condition s ⊓ c = ⊥ :=
        bot_unique ((inf_le_inf h le_rfl).trans_eq compl_inf_eq_bot)
      unfold D
      rw [z]
      exact ⟨fun _ _ => ⊥,fun _ => by simp,fun _ _ _ _ => by simp,fun _ _ _ _ => by simp⟩
    · obtain ⟨q,hq,rev⟩ := dense s h
      refine ⟨q,hq.trans hs,?_⟩
      unfold D
      rw [inf_eq_left.mpr (show condition q ≤ c from (condition_mono hq).trans h)]
      exact rev
  obtain ⟨C,good,ht,sep,_⟩ := GlobalCover.partition D full
  unfold D ReverseNeighbors at good
  choose f read one unique using good
  let d (a : C) := condition a.val
  let g (j y : V) := ⨆ a : C, d a ⊓ f a j y
  have piece (a : C) (j y : V) : d a ⊓ g j y = d a ⊓ f a j y :=
    GlobalCover.on_piece sep (fun z => f z j y) a
  have twice (a : C) (j y k z : V) :
      d a ⊓ (c ⊓ g j y ⊓ g k z) = d a ⊓ c ⊓ f a j y ⊓ f a k z := by
    rw [← inf_assoc,← inf_assoc,inf_right_comm (d a) c,piece,inf_right_comm (d a) _ c,
      inf_right_comm (d a ⊓ c),inf_right_comm (d a) c,piece,inf_right_comm (d a) _ c,
      inf_right_comm (d a ⊓ c)]
  refine ⟨g,?_,?_,?_⟩
  · intro j
    calc
      c ⊓ H.bit i j = (⨆ a, d a) ⊓ c ⊓ H.bit i j := by rw [ht,top_inf_eq]
      _ ≤ _ := by
        rw [iSup_inf_eq,iSup_inf_eq]
        apply iSup_le
        intro a
        apply (le_inf (inf_le_left.trans inf_le_left) (read a j)).trans
        rw [inf_iSup_eq]
        apply iSup_mono
        intro y
        rw [← inf_assoc]
        exact inf_le_inf (le_iSup (fun t => d t ⊓ f t j y) a) le_rfl
  · intro j k y ne
    apply GlobalCover.cover_ext (D := d) ht
    intro a
    rw [twice,inf_bot_eq]
    exact one a j k y ne
  · intro j y z ne
    apply GlobalCover.cover_ext (D := d) ht
    intro a
    rw [twice,inf_bot_eq]
    exact unique a j y z ne

/-- Either every host neighbor is already the image of a guest neighbor,
or the local degree and support bound supply an independent reverse map. -/
theorem local_reverse {G H : BooleanSimpleGraph B V} {x i : V} {c : B} {f : V → V → B}
    (single : ∀ x i j, i ≠ j → Disjoint (f x i) (f x j))
    (inj : ∀ x y i, x ≠ y → Disjoint (f x i) (f y i))
    (cover : ∀ p : P, condition p ≤ c → ∃ q ≤ p,
      (∀ j, condition q ⊓ H.bit i j ≤ ⨆ y, f y j ⊓ G.bit x y) ∨
      (∃ b : Cardinal.{u}, condition q ≤ degreePart (G.bit x) b ∧
        #{j | condition q ⊓ H.bit i j ≠ ⊥} ≤ b)) :
    ReverseNeighbors c G H x i := by
  apply reverse_dense
  intro p hp
  obtain ⟨q,hq,hit|⟨_,degree,bound⟩⟩ := cover p hp
  · refine ⟨q,hq,fun j y => f y j,hit,?_,?_⟩
    · intro j k y ne
      exact bot_unique ((inf_le_inf inf_le_right le_rfl).trans
        (disjoint_iff_inf_le.mp (single y j k ne)))
    · intro j y z ne
      exact bot_unique ((inf_le_inf inf_le_right le_rfl).trans
        (disjoint_iff_inf_le.mp (inj y z j ne)))
  exact ⟨q,hq,reverse_support degree bound⟩

#check local_reverse
#print axioms reverse_support
#print axioms reverse_dense
#print axioms local_reverse
end MixedBV.Wood
end
