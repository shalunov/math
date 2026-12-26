import MBV.TailRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P W A C : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- A chart labels the short menu exactly, using each slot and each point at most once. -/
theorem chart_of_short {D : W → B} {r : Cardinal.{u}} (h : ShortMenu r D) :
    ∃ t : PartialLabels P W (DeltaCount.Stage r), ∀ y, (⨆ i, t.a i y) = D y := by
  have degree : upperDegree D (DeltaCount.Stage r) = ⊤ := by
    obtain ⟨f,single,cover⟩ := h
    exact top_unique (le_iSup (fun a : LocalList D (DeltaCount.Stage r) => a.piece)
      ⟨⊤,f,single,fun y => inf_le_right.trans_eq (cover y).symm⟩)
  obtain ⟨a⟩ := ports_exist D (DeltaCount.Stage r)
  refine ⟨⟨a.atSlot,a.single,a.once⟩,fun y => ?_⟩
  exact (a.exactList y).trans (by rw [degree,top_inf_eq])

/-- On the overlap, match equal points in the two charts. Containment ensures
that every active source slot has a match. Vacant slots get a default value. -/
theorem chart_transfer (s : PartialLabels P W A) (t : PartialLabels P W C) [Nonempty C]
    (more : ∀ y, (⨆ i, s.a i y) ≤ ⨆ j, t.a j y) :
    ∃ m : A → C → B, Functional m ∧ ∀ i y j, s.a i y ⊓ t.a j y ≤ m i j := by
  let g (i : A) (j : C) := ⨆ y, s.a i y ⊓ t.a j y
  have single (i : A) (j k : C) (ne : j ≠ k) : Disjoint (g i j) (g i k) := by
    apply disjoint_iff_inf_le.mpr
    unfold g
    rw [iSup_inf_eq]
    refine iSup_le fun y => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun z => ?_
    rcases eq_or_ne y z with rfl | h
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (t.once y j k ne))
    exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.mp (s.single i y z h))
  obtain ⟨c⟩ := ‹Nonempty C›
  choose m total disj extendsG using fun i => totalize_partial c (g i) (single i)
  have agrees (i : A) (y : W) (j : C) : s.a i y ⊓ m i j = s.a i y ⊓ t.a j y := by
    have matchAt (k : C) : s.a i y ⊓ t.a k y ≤ m i k :=
      (le_iSup (fun z => s.a i z ⊓ t.a k z) y).trans (extendsG i k)
    refine le_antisymm ?_ (le_inf inf_le_left (matchAt j))
    have cover := (le_iSup (fun k => s.a k y) i).trans (more y)
    apply (inf_le_inf (le_inf le_rfl cover) le_rfl).trans
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun k => ?_
    rcases eq_or_ne k j with rfl | h
    · exact inf_le_left
    exact ((inf_le_inf (matchAt k) le_rfl).trans
      (disjoint_iff_inf_le.mp (disj i k j h))).trans bot_le
  exact ⟨m,⟨total,disj⟩,fun i y j => (agrees i y j).ge.trans inf_le_right⟩

#check chart_of_short
#check chart_transfer
#print axioms chart_of_short
#print axioms chart_transfer
end MixedBV
end
