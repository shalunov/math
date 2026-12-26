import MBV.TailBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ k : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- Boundedness is equivalent even to one small local tuple family,
with either roster and with no restriction on the initial cutoff. -/
theorem Mixed.bounded_iff (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) (s : Bool) {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    ¬BadCofinal A S ρ ↔ ∃ k < ρ, ∃ J : Type u, #J ≤ ρ ∧ TupleCover (ProductOrder d) J (@entry ρ k s) c := by
  constructor
  · intro no
    obtain ⟨t,ht,late⟩ := (h.full_graphs hκ).tail_singleton no
    exact ⟨succ t,hr.isSuccLimit.succ_lt ht,PUnit.{u+1},
      mk_punit.trans_le (one_lt_aleph0.le.trans hr.aleph0_le),late _ (lt_succ _) s c⟩
  rintro ⟨k,hk,J,small,cov⟩ bad
  exact h.tail_obstruction hκ hr bad hk s small hc cov

/-- At non-fixed singulars the simultaneous minima and a single receiving
tuple on both tails are attained together exactly in the bounded case. -/
theorem Mixed.bounded_selection (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (tf : TailFunctions (ProductOrder d)) (hr : ρ.IsSingular)
    {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hθ : α.card + ℵ₀ < ρ) :
    ¬BadCofinal A S ρ ↔
      ∃ t < ρ, α.card + ℵ₀ ≤ t ∧ succ t < ρ ∧
        TailMinimum (ProductOrder d) ρ (α.card + ℵ₀) (succ t) ∧
        ∀ s : Bool, TupleCover (ProductOrder d) PUnit.{u+1} (@entry ρ (succ t) s) ⊤ := by
  constructor
  · intro no
    obtain ⟨t,ht,lo,hi,menu,one⟩ := h.common_cut hκ tf hr he hθ
    exact ⟨t,ht,lo,hi,menu,one no⟩
  rintro ⟨t,_,_,hi,_,both⟩
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    let p : ProductOrder d := fun i => Classical.choice (d i).nonempty
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  exact (h.bounded_iff hκ hr true full).mpr ⟨_,hi,PUnit.{u+1},
    mk_punit.trans_le (one_lt_aleph0.le.trans hr.aleph0_le),both true⟩

/-- Determined cases of the valency comparison, and the remaining bounds.
All comparisons concern the same cap enumeration and Boolean context. -/
theorem Mixed.val_comparison (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (root : RootValencies A S (ProductOrder d)) (fixed : FixedValencies (ProductOrder d))
    (hr : ρ.IsSingular) (l : Levels ρ) (s : Bool)
    {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    (tailNumber ρ s c ≤ namedValNumber l c ∧ namedValNumber l c ≤ succ ρ) ∧
    (BadCofinal A S ρ → tailNumber ρ s c = namedValNumber l c) ∧
    (namedValNumber l c ≤ ρ → ℵ_ ρ.ord ≠ ρ ∧ ¬BadCofinal A S ρ ∧
      tailNumber ρ s c = 1) := by
  classical
  have cap := ((root ρ hr).2 l).2.1 c
  have high (bad : ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ) :=
    (fixed.successor_case root hr bad l).2.2.1 c hc
  refine ⟨⟨?_,cap⟩,?_,?_⟩
  · by_cases hf : ℵ_ ρ.ord = ρ
    · rw [high (.inl hf),h.tail_number hκ hr s hc]
      split
      · exact le_rfl
      · exact (one_lt_aleph0.le.trans hr.aleph0_le).trans (le_succ _)
    exact h.tail_le_val hκ hr hf l hc s
  · intro bad
    rw [high (.inr bad),h.tail_number hκ hr s hc,ite_eq_left bad]
  · intro small
    have hn : ¬ (ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ) := fun bad =>
      (lt_succ ρ).not_ge ((high bad).symm.trans_le small)
    obtain ⟨nf,no⟩ := not_or.mp hn
    exact ⟨nf,no,(h.tail_number hκ hr s hc).trans (ite_eq_right no)⟩

#print axioms Mixed.bounded_iff
#print axioms Mixed.bounded_selection
#print axioms Mixed.val_comparison
end MixedBV
end
