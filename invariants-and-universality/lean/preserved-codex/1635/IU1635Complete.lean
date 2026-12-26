import IU1635Horizontal

/-! §16.3.5, uni:locked:block. Discharge the exact producer on
the original selected stations and apply the existing whole receiver. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
universe u
namespace IU1635

theorem clean_pair_lemma : CleanPairLemma.{u} := by
  intro Λ θ ν h
  exact (chosen h).signed.clean_pair (h.next ▸ h) (chosen h).original_captures

/-- The locked-row block including both incompatible continuations. -/
theorem uni_locked_block_complete :
    ∀ Λ θ ν : Cardinal.{u}, Hyp Λ θ ν → LockedBlock Λ θ ν :=
  uni_locked_block clean_pair_lemma

end IU1635
