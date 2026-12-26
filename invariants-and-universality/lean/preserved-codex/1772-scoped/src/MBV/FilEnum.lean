import MBV.TailRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P V : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "K" => DeltaCount.Stage r

/-- When the input and output orders are the same, every occupied input
slot k has already been taken by the end of step k. -/
private theorem occupied_by_index (A : K → B) (k : K) :
    A k ≤ ⨆ i : Iic k, preferredEnumeration A i.val k := by
  induction k using (wellFounded_lt (α := K)).induction with
  | h k ih =>
    let T : K → K → B := preferredEnumeration A
    let seen (j : K) := ⨆ i : Iio k, T i.val j
    have old (j : Iio k) : A j.val ≤ seen j.val := by
      apply (ih j.val j.property).trans
      apply iSup_le
      intro i
      exact le_iSup_of_le (⟨i.val,mem_Iio.mpr (lt_of_le_of_lt (mem_Iic.mp i.property) (mem_Iio.mp j.property))⟩ : Iio k) le_rfl
    have gone : (⨆ j : Iio k, A j.val ⊓ (seen j.val)ᶜ) = ⊥ := by
      apply bot_unique
      apply iSup_le
      intro j
      exact (inf_le_inf (old j) le_rfl).trans_eq inf_compl_eq_bot
    have diag : T k k = A k ⊓ (seen k)ᶜ := by
      have h := preferredEnumeration_step A k k
      change T k k = A k ⊓ (seen k)ᶜ ⊓ (⨆ j : Iio k, A j.val ⊓ (seen j.val)ᶜ)ᶜ at h
      rw [gone,compl_bot,inf_top_eq] at h
      exact h
    calc
      A k = A k ⊓ (seen k ⊔ (seen k)ᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
      _ = (A k ⊓ seen k) ⊔ T k k := by rw [inf_sup_left,diag]
      _ ≤ _ := by
        apply sup_le
        · apply inf_le_of_right_le
          apply iSup_le
          intro j
          exact le_iSup_of_le (⟨j.val,mem_Iic.mpr (mem_Iio.mp j.property).le⟩ : Iic k) le_rfl
        · exact le_iSup_of_le (⟨k,mem_Iic.mpr le_rfl⟩ : Iic k) le_rfl

/-- Compact the occupied slots of the partial neighborhood list in their
ground order. A gap at i would give a list on the smaller initial segment
on that very Boolean piece, contrary to minimality. -/
theorem exact_enumeration {D : V → B} {c : B}
    (hi : c ≤ upperDegree D K)
    (least : ∀ a < r, Disjoint c (upperDegree D (DeltaCount.Stage a))) :
    ∃ f : K → V → B,
      (∀ i y z, y ≠ z → Disjoint (f i y) (f i z)) ∧
      (∀ y i j, i ≠ j → Disjoint (f i y) (f j y)) ∧
      (∀ i, (⨆ y, f i y) = c) ∧ (∀ y, (⨆ i, f i y) = c ⊓ D y) := by
  let p := ports D K
  let A (k : K) := c ⊓ (⨆ y, p.atSlot k y)
  let T : K → K → B := preferredEnumeration A
  let f (i : K) (y : V) := ⨆ k, T i k ⊓ p.atSlot k y
  have original (y : V) : (⨆ k, A k ⊓ p.atSlot k y) = c ⊓ D y := by
    calc
      (⨆ k, A k ⊓ p.atSlot k y) = ⨆ k, c ⊓ p.atSlot k y := by
        apply iSup_congr
        intro k
        unfold A
        rw [inf_assoc,inf_eq_right.mpr (le_iSup (p.atSlot k) y)]
      _ = c ⊓ D y := by rw [← inf_iSup_eq,p.exactList,← inf_assoc,inf_eq_left.mpr hi]
  have single (i : K) (y z : V) (ne : y ≠ z) : Disjoint (f i y) (f i z) := by
    apply disjoint_iff_inf_le.mpr
    unfold f
    rw [iSup_inf_eq]
    apply iSup_le
    intro k
    rw [inf_iSup_eq]
    apply iSup_le
    intro m
    rcases eq_or_ne k m with rfl|hn
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (p.single k y z ne))
    · exact (inf_le_inf inf_le_left inf_le_left).trans
        (disjoint_iff_inf_le.mp (preferredEnumeration_functional A i hn))
  refine ⟨f,single,?_,?_,?_⟩
  · intro y i j ne
    apply disjoint_iff_inf_le.mpr
    unfold f
    rw [iSup_inf_eq]
    apply iSup_le
    intro k
    rw [inf_iSup_eq]
    apply iSup_le
    intro m
    rcases eq_or_ne k m with rfl|hn
    · apply (inf_le_inf inf_le_left inf_le_left).trans
      apply disjoint_iff_inf_le.mp
      rcases lt_or_gt_of_ne ne with h|h
      · exact preferredEnumeration_distinct A h k
      · exact (preferredEnumeration_distinct A h k).symm
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (p.once y k m hn))
  · intro i
    have occupied : (⨆ y, f i y) = ⨆ k, T i k := by
      unfold f
      rw [iSup_comm]
      apply iSup_congr
      intro k
      rw [← inf_iSup_eq]
      exact inf_eq_left.mpr ((preferredEnumeration_le A i k).trans inf_le_right)
    rw [occupied]
    apply le_antisymm (iSup_le fun k => (preferredEnumeration_le A i k).trans inf_le_left)
    let hole := c ⊓ (⨆ k, T i k)ᶜ
    have early (y : V) : hole ⊓ D y ≤ ⨆ j : Iio i, f j.val y := by
      unfold hole
      rw [inf_right_comm,← original y,iSup_inf_eq]
      apply iSup_le
      intro k
      rw [inf_right_comm]
      apply (inf_le_inf (preferredEnumeration_full_or_seen A i k) le_rfl).trans
      rw [iSup_inf_eq]
      exact iSup_mono fun j => le_iSup (fun m => T j.val m ⊓ p.atSlot m y) k
    obtain ⟨e⟩ := (Cardinal.eq (α := DeltaCount.Stage #(Iio i)) (β := Iio i)).mp
      (mk_ord_toType _)
    let short : LocalList D (DeltaCount.Stage #(Iio i)) :=
      ⟨hole,fun j => f (e j).val,fun j => single (e j).val,fun y =>
        (early y).trans_eq (e.surjective.iSup_comp (fun j : Iio i => f j.val y)).symm⟩
    have hshort : hole ≤ upperDegree D (DeltaCount.Stage #(Iio i)) :=
      le_iSup (fun d : LocalList D (DeltaCount.Stage #(Iio i)) => d.piece) short
    apply disjoint_compl_right_iff.mp
    apply disjoint_iff_inf_le.mpr
    exact (le_inf inf_le_left hshort).trans
      (disjoint_iff_inf_le.mp (least _ (DeltaCount.stage_initial_small i)))
  · intro y
    unfold f
    rw [iSup_comm,← original y]
    apply iSup_congr
    intro k
    rw [← iSup_inf_eq]
    have covered : (⨆ i, T i k) = A k := by
      apply le_antisymm (iSup_le fun i => preferredEnumeration_le A i k)
      apply (occupied_by_index A k).trans
      exact iSup_le fun i => le_iSup (fun j => T j k) i.val
    rw [covered]

#print axioms occupied_by_index
#print axioms exact_enumeration
end MixedBV
end
