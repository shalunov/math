import Resampling

namespace SingleRows
open Filter TopologicalSpace

/-- One-sided Kuratowski–Ulam. No regularity of the original predicate is required. -/
theorem residual_section {P : Rows × Rows → Prop} (h : ∀ᶠ p in residual (Rows × Rows), P p) :
    ∀ᶠ x in residual Rows, ∀ᶠ y in residual Rows, P (x,y) := by
  suffices hf : (residual Rows).curry (residual Rows) ≤ residual (Rows × Rows) from hf h
  refine le_countableGenerate_iff_of_countableInterFilter.mpr ?_
  rintro s ⟨ho,hd⟩
  have B := isBasis_countableBasis Rows
  have d : ∀ᶠ x in residual Rows, Dense {y | (x,y) ∈ s} := by
    simp_rw [B.dense_iff]
    refine (eventually_countable_ball (countable_countableBasis Rows)).mpr fun U hu => ?_
    by_cases ne : U.Nonempty
    · have op := B.isOpen hu
      have den : Dense (Prod.fst '' (s ∩ Prod.snd ⁻¹' U)) := by
        refine dense_iff_inter_open.mpr fun V ov nv => ?_
        obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hs⟩ := hd.inter_open_nonempty _ (ov.prod op) (nv.prod ne)
        exact ⟨x,hx,(x,y),⟨hs,hy⟩,rfl⟩
      filter_upwards [residual_of_dense_open
        (isOpenMap_fst _ (ho.inter (op.preimage continuous_snd))) den]
        with x hx
      obtain ⟨⟨u,v⟩,⟨hs,hv⟩,rfl⟩ := hx
      exact fun _ => ⟨v,hv,hs⟩
    · exact Eventually.of_forall fun _ h => (ne h).elim
  exact mem_curry_iff.mpr (d.mono fun _ h =>
    residual_of_dense_open (ho.preimage (continuous_const.prodMk continuous_id)) h)

/-- Swapping exactly the chosen rows is a homeomorphism of the pair space. -/
theorem residual_splice (a : Set ℕ) :
    Tendsto (splice a) (residual _) (residual _) := by
  let t := fun p : Rows × Rows => (splice a p, splice a p.swap)
  have c : Continuous (splice a) := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ a <;> simp [splice,h] <;> fun_prop
  have ct : Continuous t := c.prodMk (c.comp continuous_swap)
  have inv : Function.Involutive t := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ a <;> simp [t,splice,h]
  let e : (Rows × Rows) ≃ₜ (Rows × Rows) := ⟨inv.toPerm t,ct,ct⟩
  exact tendsto_residual_of_isOpenMap (continuous_fst.comp e.continuous)
    (isOpenMap_fst.comp e.isOpenMap)

end SingleRows
