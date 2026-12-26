import MBV.TailFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- Choose one injection for the whole earlier entry. Its inverse at the
later images gives the stored addresses, with the same choice at every x. -/
theorem injection_read {P X Y : Type u} [Preorder P] {Z : Type u}
    (e : Z → X → Y → PosetRO P) (fe : ∀ j, Functional (e j))
    (ie : ∀ j i k y, i ≠ k → Disjoint (e j i y) (e j k y))
    (f : X → Y → PosetRO P) (ff : Functional f)
    (cov : (⨆ j, ⨅ y, (⨆ i, f i y) ⇨ (⨆ i, e j i y)) = ⊤) :
    ∃ read : Z → PosetRO P, (⨆ j, read j) = ⊤ ∧
      (∀ j k, j ≠ k → Disjoint (read j) (read k)) ∧
      ∃ g : X → X → PosetRO P, Functional g ∧
        ∀ j x i y, read j ⊓ g x i ⊓ e j i y ≤ f x y := by
  obtain ⟨read,all,sub,sep⟩ := arbitrary_cover_partition
    (fun j => ⨅ y, (⨆ i, f i y) ⇨ (⨆ i, e j i y)) cov
  let L (j : Z) (x i : X) := ⨆ y, f x y ⊓ e j i y
  let g (x i : X) := ⨆ j, read j ⊓ L j x i
  have one (j : Z) (x i k : X) (ne : i ≠ k) : Disjoint (L j x i) (L j x k) := by
    apply disjoint_iff_inf_le.mpr
    unfold L
    rw [iSup_inf_eq]
    apply iSup_le
    intro y
    rw [inf_iSup_eq]
    apply iSup_le
    intro z
    rcases eq_or_ne y z with rfl|hn
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (ie j i k y ne))
    · exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.mp (ff.2 x y z hn))
  refine ⟨read,all,sep,g,⟨?_,?_⟩,?_⟩
  · intro x
    apply top_unique
    apply all.ge.trans
    apply iSup_le
    intro j
    have eq : read j = ⨆ y, read j ⊓ f x y := by
      rw [← inf_iSup_eq,ff.1,inf_top_eq]
    rw [eq]
    apply iSup_le
    intro y
    have h : read j ⊓ f x y ≤ ⨆ i, e j i y :=
      (inf_le_inf le_rfl (le_iSup (fun i => f i y) x)).trans
        (le_himp_iff.mp ((sub j).trans (iInf_le _ y)))
    apply (le_inf le_rfl h).trans
    rw [inf_iSup_eq]
    apply iSup_mono
    intro i
    rw [inf_assoc]
    exact le_iSup_of_le j (inf_le_inf le_rfl (le_iSup (fun z => f x z ⊓ e j i z) y))
  · intro x i k ne
    apply disjoint_iff_inf_le.mpr
    unfold g
    rw [iSup_inf_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro t
    rcases eq_or_ne j t with rfl|hn
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (one j x i k ne))
    · exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.mp (sep j t hn))
  · intro j x i y
    have eq : read j ⊓ g x i = read j ⊓ L j x i :=
      GlobalCover.on_piece sep (fun t => L t x i) j
    rw [eq,inf_assoc]
    apply inf_le_of_right_le
    unfold L
    rw [iSup_inf_eq]
    apply iSup_le
    intro z
    rcases eq_or_ne z y with rfl|ne
    · exact inf_le_left.trans inf_le_left
    · exact ((inf_le_inf inf_le_right le_rfl).trans
        (disjoint_iff_inf_le.mp ((fe j).2 i z y ne))).trans bot_le

#print axioms injection_read
end MixedBV
end
