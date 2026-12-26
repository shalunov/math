import IU1635Iteration
import ProductArithmetic1634
import PowerWitness1634

/-! Convert the immutable §16.3.5 power test to and from the graph
cardinality test on the entire named power set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {P : Type u} [Preorder P] {κ θ : Cardinal.{u}}

theorem ownerWitness (h : IU1635.PowerEq P κ θ) :
    ∃ f : Color θ → Color κ → PosetRO P,
      ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
  have next (i : Color θ) (g : ∀ j : Color θ, j < i → Color κ → PosetRO P) :
      ∃ b : Color κ → PosetRO P, ∀ j (hj : j < i), beq (bitsName b) (bitsName (g j hj)) = ⊥ := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #(Set.Iio i))
    obtain ⟨b,hb⟩ := h.2 _ (DeltaCount.stage_initial_small i) (fun t => g (e t) (e t).property)
    refine ⟨b,fun j hj => ?_⟩
    have he := hb (e.symm ⟨j,hj⟩)
    rw [e.apply_symm_apply] at he
    rw [bitsName_eq]
    exact he
  let step (i : Color θ) (g : ∀ j : Color θ, j < i → Color κ → PosetRO P) := (next i g).choose
  let f : Color θ → Color κ → PosetRO P := wellFounded_lt.fix step
  have ht (i j : Color θ) (hji : j < i) : beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
    have he : f i = step i (fun k _ => f k) := wellFounded_lt.fix_eq step i
    rw [he]
    exact (next i (fun k _ => f k)).choose_spec j hji
  refine ⟨f,fun i j hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hij|hji
  · rw [beq_symm]; exact ht _ _ hij
  · exact ht _ _ hji

theorem ofPowerEq (hκ : ℵ₀ ≤ θ) (h : IU1635.PowerEq P κ θ)
    (hp : (cardinalCollapseTruth θ : PosetRO P) = ⊥) : Power (PosetRO P) κ θ := by
  obtain ⟨f,hf⟩ := ownerWitness h
  obtain ⟨D,hD⟩ := h.1
  refine powerFromList hκ hp f hf D (fun g => ?_)
  simp only [bitsName_eq]
  exact hD g

theorem toPowerEq [Nonempty P] (h : Power (PosetRO P) κ θ) :
    IU1635.PowerEq P κ θ := by
  constructor
  · obtain ⟨E,hE,hsmall,_⟩ := h
    let p := Classical.arbitrary P
    have ht : condition p ≠ ⊥ := fun e => roSet_bot p ((condition_le_iff _ _).mp e.le)
    have : Nontrivial (PosetRO P) := ⟨⟨condition p,⊥,ht⟩⟩
    obtain ⟨f,hf,hs⟩ := Raw.enumerate bot_lt_top hsmall.ge
    let d (i : Color θ) (k : Color κ) := mem (check (ordLabel κ.ord k)) (f i)
    have he (i : Color θ) : beq (f i) (bitsName (d i)) = ⊤ := by
      have hi := (hf i).trans_eq (hE (f i))
      have hn := normalize_check_subset (ordPreset κ.ord) hi
      rw [check_ordPreset] at hn
      exact top_unique hn
    refine ⟨d,fun g => top_unique ?_⟩
    have hcov := hs (bitsName g)
    rw [hE,bitsName_sub,top_inf_eq] at hcov
    refine hcov.trans (iSup_mono fun i => ?_)
    refine ((le_inf le_rfl (le_top.trans (he i).ge)).trans (beq_trans _ _ _)).trans_eq ?_
    exact bitsName_eq _ _
  · intro μ hμ f
    obtain ⟨g,hg⟩ := freshBits h ((mk_ord_toType μ).trans_lt hμ) f
    exact ⟨g,fun i => (bitsName_eq _ _).symm.trans (hg i)⟩

end IU1634
#print axioms IU1634.ofPowerEq
#print axioms IU1634.toPowerEq
