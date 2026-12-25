import BNames
import BGLookup
import BParam

noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks
open _root_.Blocks.Names Cardinal InvariantsUniversality.KunenBorel
open BorelWordTests
variable {T : Set Law} {n : ℕ} {D : Type} [CommGroup D]
    (Ω : Set (Profile T n ℵ₀ Labels D)) (e : ℝ ≃ᵐ Labels) (w : ∀ m, ℕ → Local T ℵ₀ m)

theorem label_real : Nonempty (ℝ ≃ᵐ Labels) := by
  let f : Cantor → Labels := fun x => toLex (toLex x,toLex x)
  have inj : Function.Injective f := fun _ _ h => congrArg (fun p : Labels => ofLex (ofLex p).1) h
  have nc : ¬Countable Labels := by
    intro h
    have hc := (mk_le_of_injective inj).trans (mk_le_aleph0_iff.mpr h)
    exact aleph0_lt_continuum.not_ge (cantor_cardinal.ge.trans hc)
  exact ⟨PolishSpace.measurableEquivOfNotCountable not_countable nc⟩

theorem chart_onto (hw : ∀ m, Function.Surjective (w m)) (x : Lower Ω) :
    ∃ m v j, chart Ω e w m v j = x := by
  obtain ⟨y,rfl⟩ := lower_onto Ω x
  obtain ⟨m,v,z,rfl⟩ := expand_all T y
  obtain ⟨j,rfl⟩ := hw m z
  refine ⟨m,e.symm ∘ v,j,?_⟩
  have eq : e ∘ (e.symm ∘ v) = v := funext fun _ => e.apply_symm_apply _
  rw [chart,eq]

theorem chart_recode (hw : ∀ m, Function.Surjective (w m)) : Recode (chart Ω e w) := by
  intro m v j l u h
  have h' : Set.range (e ∘ v) ∩ Set.range (e ∘ v) ⊆ Set.range (e ∘ u) := by
    rw [Set.range_comp, Set.range_comp]
    exact Set.inter_subset_left.trans (Set.image_mono h)
  obtain ⟨z,hz⟩ := expand_mask T _ _ _ h' (w m j)
  obtain ⟨a,rfl⟩ := hw l z
  refine ⟨a,?_⟩
  unfold chart
  rw [hz,lower_mask Ω _ _ _ _ rfl]

theorem chart_inter (hw : ∀ m, Function.Surjective (w m)) : Inter (chart Ω e w) := by
  intro x m v j l u i h₁ h₂
  obtain ⟨r,t,ht⟩ := _root_.Blocks.System.params_of_finite _
    ((Set.finite_range v).inter_of_left (Set.range u))
  have h' : Set.range (e ∘ v) ∩ Set.range (e ∘ u) ⊆ Set.range (e ∘ t) := by
    rw [Set.range_comp, Set.range_comp, Set.range_comp,ht,Set.image_inter e.injective]
  obtain ⟨z,hz⟩ := expand_mask T _ _ _ h' (w m j)
  obtain ⟨a,rfl⟩ := hw r z
  refine ⟨r,t,a,?_,ht.le⟩
  unfold chart
  rw [hz,lower_mask Ω _ _ (w m j) (w l i) (h₁.trans h₂.symm)]
  exact h₂

end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end
