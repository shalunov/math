import Supports1639
import Antichain1631
import UniformArrayCoreExact

/-! §16.3.9. A ccc Boolean completion of the union of a κ⁺-chain
of complete subalgebras. We require only closure under joins and order
density of the union. Every family of at most κ Boolean entries belongs
to one bounded stage. No cardinal bound on the entire union is assumed. -/
set_option autoImplicit false
set_option warningAsError true
open Cardinal IU.Root.Packing IU1631 IU1632
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {R : Slot (Order.succ κ) → Set B}

theorem partition_countable {I : Type u}
    (hc : ∀ A : Set B, IsAntichainBV A → A.Countable) (a : Index B I) :
    #{i : I // a.piece i ≠ ⊥} ≤ ℵ₀ := by
  let S := {i : I // a.piece i ≠ ⊥}
  let f (i : S) := a.piece i.val
  have hp (i j : S) (h : i ≠ j) : Disjoint (f i) (f j) :=
    a.apart (fun e => h (Subtype.ext e))
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    have hh := hp i j hne
    rw [← he, disjoint_self] at hh
    exact i.property hh
  rw [← mk_range_eq f hi]
  apply le_aleph0_iff_set_countable.mpr
  apply hc
  constructor
  · rintro ⟨i,he⟩
    exact i.property he
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact hp i j (fun e => h (congrArg f e))

theorem localize_bit (hk : ℵ₀ ≤ κ)
    (hc : ∀ A : Set B, IsAntichainBV A → A.Countable)
    (hm : Monotone R) (hj : ∀ i S, S ⊆ R i → sSup S ∈ R i)
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w ∈ R i, w ≠ ⊥ ∧ w ≤ z)
    (b : B) : ∃ i, b ∈ R i := by
  let S (i : Slot (Order.succ κ)) := R i ∩ Set.Iic b
  let f := fun i => sSup (S i)
  have hle (i) : f i ≤ b := sSup_le fun _ h => h.2
  have ht : b ≤ ⨆ i, f i := by
    apply disjoint_compl_right_iff.mp
    apply disjoint_iff.mpr
    by_contra hn
    obtain ⟨i,w,hw,hnw,h⟩ := hd _ hn
    have hw' : w ≤ ⨆ j, f j :=
      le_iSup_of_le i (le_sSup (show w ∈ S i from ⟨hw, h.trans inf_le_left⟩))
    exact hnw (bot_unique ((le_inf hw' (h.trans inf_le_right)).trans_eq inf_compl_eq_bot))
  let : Nonempty (Slot (Order.succ κ)) := slot_nonempty (hk.trans (Order.le_succ κ))
  obtain ⟨a,ha⟩ := Index.select f ht
  obtain ⟨i,hi⟩ := bounded hk ((partition_countable hc a).trans hk) Subtype.val
  have he : b = f i := by
    apply le_antisymm _ (hle i)
    calc
      b = b ⊓ (⨆ j, a.piece j) := by rw [a.total, inf_top_eq]
      _ ≤ f i := by
        rw [inf_iSup_eq]
        refine iSup_le fun j => ?_
        by_cases hz : a.piece j = ⊥
        · rw [hz,inf_bot_eq]; exact bot_le
        exact (ha j).trans (sSup_le_sSup
          (Set.inter_subset_inter_left _ (hm (hi ⟨j,hz⟩).le)))
  exact ⟨i, he.symm ▸ hj i (S i) Set.inter_subset_left⟩

theorem localize (hk : ℵ₀ ≤ κ)
    (hc : ∀ A : Set B, IsAntichainBV A → A.Countable)
    (hm : Monotone R) (hj : ∀ i S, S ⊆ R i → sSup S ∈ R i)
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w ∈ R i, w ≠ ⊥ ∧ w ≤ z)
    {X : Type u} (hx : #X ≤ κ) (F : X → B) :
    ∃ i, ∀ j ≥ i, ∀ x, F x ∈ R j := by
  choose t ht using fun x => localize_bit hk hc hm hj hd (F x)
  obtain ⟨i,hi⟩ := bounded hk hx t
  exact ⟨i,fun j hij x => hm ((hi x).le.trans hij) (ht x)⟩

end IU1639
