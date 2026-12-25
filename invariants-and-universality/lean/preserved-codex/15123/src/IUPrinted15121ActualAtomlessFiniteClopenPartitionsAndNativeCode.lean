import Mathlib.Order.Atoms
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.LocallyConstant.Basic

namespace InvariantsUniversality.ResidualDetector

noncomputable section

universe u v

variable {B : Type u} {I : Type v}

/-- Split the actual nonzero Boolean element into two nonzero disjoint parts. -/
private theorem actualAtomless_split [BooleanAlgebra B] (hAtomless : ∀ z : B, ¬ IsAtom z)
    (b : B) (hb : b ≠ ⊥) :
    ∃ x y : B, x ≠ ⊥ ∧ y ≠ ⊥ ∧ Disjoint x y ∧ x ⊔ y = b := by
  have h : ∃ x : B, x ≠ ⊥ ∧ x < b := by
    by_contra hn
    exact hAtomless b ⟨hb, fun x hx => by
      by_contra hx₀
      exact hn ⟨x, hx₀, hx⟩⟩
  obtain ⟨x, hx₀, hxb⟩ := h
  let y := b \ x
  have hJoin : x ⊔ y = b := sup_sdiff_cancel_right hxb.le
  have hy₀ : y ≠ ⊥ := by
    intro he
    exact hxb.ne (by simpa only [he, sup_bot_eq] using hJoin)
  exact ⟨x, y, hx₀, hy₀, disjoint_sdiff_self_right, hJoin⟩

/-- Every prescribed nonempty finite pattern indexes a partition of the
actual nonzero element b. No empty parts, further refinement axiom or
substituted ambient piece is allowed. -/
theorem actualAtomless_partition_on_finset [BooleanAlgebra B] (hAtomless : ∀ z : B, ¬ IsAtom z)
    (b : B) (hb : b ≠ ⊥) (s : Finset I) (hs : s.Nonempty) :
    ∃ p : I → B, (∀ i ∈ s, p i ≠ ⊥) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i) (p j)) ∧ s.sup p = b := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact (Finset.not_nonempty_empty h).elim
  | insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, hDis, hSup⟩ := ih hs
      obtain ⟨c, hc⟩ := hs
      obtain ⟨x, y, hx, hy, hXY, hJoin⟩ := actualAtomless_split hAtomless (p c) (hp c hc)
      have hX : x ≤ p c := by rw [← hJoin]; exact le_sup_left
      have hY : y ≤ p c := by rw [← hJoin]; exact le_sup_right
      have hpLe (i : I) (hi : i ∈ s) : p i ≤ b := by
        rw [← hSup]
        exact Finset.le_sup hi
      let q (i : I) : B := if i = a then y else if i = c then x else p i
      have havoids (i : I) (hi : i ∈ s) : i ≠ a := by
        intro h
        subst i
        exact ha hi
      have hqa : q a = y := by simp [q]
      have hqc : q c = x := by simp [q, havoids c hc]
      have hqOther (i : I) (hia : i ≠ a) (hic : i ≠ c) : q i = p i := by simp [q, hia, hic]
      have hqOld (i : I) (hi : i ∈ s) : q i ≤ p i := by
        by_cases hic : i = c
        · subst i
          rw [hqc]
          exact hX
        · exact le_of_eq (hqOther i (havoids i hi) hic)
      have hNewDis (i : I) (hi : i ∈ s) : Disjoint (q a) (q i) := by
        by_cases hic : i = c
        · subst i
          rw [hqa, hqc]
          exact hXY.symm
        · rw [hqa]
          exact (hDis c hc i hi (Ne.symm hic)).mono hY (hqOld i hi)
      have hqBound (i : I) (hi : i ∈ insert a s) : q i ≤ b := by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hqa]
          exact hY.trans (hpLe c hc)
        · exact (hqOld i hi).trans (hpLe i hi)
      refine ⟨q, ?_, ?_, le_antisymm (Finset.sup_le hqBound) ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hqa]
          exact hy
        · by_cases hic : i = c
          · subst i
            rw [hqc]
            exact hx
          · rw [hqOther i (havoids i hi) hic]
            exact hp i hi
      · intro i hi j hj hij
        by_cases hia : i = a
        · subst i
          exact hNewDis j (Finset.mem_of_mem_insert_of_ne hj hij.symm)
        · have hi' := Finset.mem_of_mem_insert_of_ne hi hia
          by_cases hja : j = a
          · subst j
            exact (hNewDis i hi').symm
          · have hj' := Finset.mem_of_mem_insert_of_ne hj hja
            exact (hDis i hi' j hj' hij).mono (hqOld i hi') (hqOld j hj')
      · rw [← hSup]
        apply Finset.sup_le
        intro i hi
        by_cases hic : i = c
        · subst i
          have hx' : x ≤ (insert a s).sup q := by
            rw [← hqc]
            exact Finset.le_sup (Finset.mem_insert_of_mem hc)
          have hy' : y ≤ (insert a s).sup q := by
            rw [← hqa]
            exact Finset.le_sup (Finset.mem_insert_self a s)
          rw [← hJoin]
          exact sup_le hx' hy'
        · rw [← hqOther i (havoids i hi) hic]
          exact Finset.le_sup (Finset.mem_insert_of_mem hi)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      rw [Finset.insert_empty]
      refine ⟨fun _ => b, fun _ _ => hb, ?_, Finset.sup_singleton⟩
      intro i hi j hj hij
      exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim

open TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- The unique clopen label is a native locally constant map on the actual
occupied clopen. Every fiber is precisely its prescribed part. -/
theorem actualFiniteClopenPartition_locallyConstant (b : Clopens X) (s : Finset I)
    (p : I → Clopens X)
    (hDis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i) (p j))
    (hSup : s.sup p = b) :
    ∃ code : LocallyConstant {x : X // x ∈ b} {i : I // i ∈ s},
      ∀ (x : {x : X // x ∈ b}) (i : {i : I // i ∈ s}), code x = i ↔ x.val ∈ p i.val := by
  classical
  have hCover (x : {x : X // x ∈ b}) : ∃ i : {i : I // i ∈ s}, x.val ∈ p i.val := by
    have hx : x.val ∈ (↑(s.sup p) : Set X) := by
      rw [hSup]
      exact x.property
    rw [Clopens.coe_finset_sup] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, his⟩, hix⟩
  let q (x : {x : X // x ∈ b}) : {i : I // i ∈ s} := (hCover x).choose
  have hReads (x : {x : X // x ∈ b}) (i : {i : I // i ∈ s}) : q x = i ↔ x.val ∈ p i.val := by
    constructor
    · intro h
      rw [← h]
      exact (hCover x).choose_spec
    · intro hx
      apply Subtype.ext
      by_contra hne
      have hd : Disjoint (p (q x).val : Set X) (p i.val : Set X) :=
        Clopens.coe_disjoint.mpr (hDis (q x).val (q x).property i.val i.property hne)
      exact Set.disjoint_left.mp hd (hCover x).choose_spec hx
  refine ⟨⟨q, IsLocallyConstant.iff_isOpen_fiber.mpr ?_⟩, hReads⟩
  intro i
  have he : q ⁻¹' {i} = Subtype.val ⁻¹' (p i.val : Set X) := by
    ext x
    exact hReads x i
  rw [he]
  exact (p i.val).isOpen.preimage continuous_subtype_val

/-- Actual finite pattern realization inside a nonzero atomless clopen,
with both the finite join and the literal native fiber map. -/
theorem actualAtomlessClopen_partition_and_code
    (hAtomless : ∀ z : Clopens X, ¬ IsAtom z)
    (b : Clopens X) (hb : b ≠ ⊥) (s : Finset I) (hs : s.Nonempty) :
    ∃ p : I → Clopens X, (∀ i ∈ s, p i ≠ ⊥) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i) (p j)) ∧ s.sup p = b ∧
      ∃ code : LocallyConstant {x : X // x ∈ b} {i : I // i ∈ s},
        ∀ (x : {x : X // x ∈ b}) (i : {i : I // i ∈ s}), code x = i ↔ x.val ∈ p i.val := by
  obtain ⟨p, hp, hDis, hSup⟩ := actualAtomless_partition_on_finset hAtomless b hb s hs
  exact ⟨p, hp, hDis, hSup, actualFiniteClopenPartition_locallyConstant b s p hDis hSup⟩

#print axioms actualAtomless_partition_on_finset
#print axioms actualFiniteClopenPartition_locallyConstant
#print axioms actualAtomlessClopen_partition_and_code

end
end InvariantsUniversality.ResidualDetector
