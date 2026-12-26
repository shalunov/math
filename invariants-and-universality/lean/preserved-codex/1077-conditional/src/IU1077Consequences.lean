import IU1077Action
import IU1077Rigidity
import IU1077Monster

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function Subgroup InvariantsUniversality.RankCut
variable {J D K : Type} [Group J] [Group D] [Group K]
    [Infinite J] [IsSimpleGroup J] [Group.FG J] [Infinite D] [IsSimpleGroup D]

/-- Only the specific probe and specific restricted wreath group. This
neither asserts nor uses a transfer theorem for general quotients. -/
theorem no_probe (hj : QuasiFinite J) (hd : QuasiFinite D) (hk : Kazhdan D)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction (Witness J D) X] [MeasurableConstSMul (Witness J D) X]
    (f : Shots (Probe D) → X) : ¬ admissible J D f := by
  intro hf
  have := kazhdan_fg hd hk
  have := countable_fg J
  have := countable_fg D
  obtain ⟨F,c,hc⟩ := action_obstruction hj hd f hf
  have : Countable (Q F) := (QuotientGroup.mk'_surjective (F.subgroupOf (NQ F))).countable
  have hi : Injective (MonoidHom.inl D F₂) := fun _ _ he => congrArg Prod.fst he
  obtain ⟨π,t,ht⟩ := bernoulli_rigidity _ hi hk (normal_left D F₂) c
  exact hc π t ht

variable [Countable K] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction K X] [MeasurableConstSMul K X] [IsCancelSMul K X]

/-- Each individual layer would embed into the very same target. -/
theorem layer_embedding (hd : QuasiFinite D) (hk : Kazhdan D)
    (e : center (Cover.U J) ≃* FreeCentre)
    (f : Subgroup (Witness J D) → X)
    (h : BorelReduction (sigmaRel (Witness J D)) (MulAction.orbitRel K X) f) (P : Pr) :
    ∃ π : L e P D →* K, Injective π := by
  have := kazhdan_fg hd hk
  have : Group.IsPerfect J := simple_perfect
  have : Group.FG (Cover.U J) := Cover.fg
  have : Countable (L e P D) := countable_fg _
  let g (b : Shots (L e P D)) := (Wr.lampsOn b).comap (Wr.push (quotientMove e P D))
  have hg : BorelReduction (bernoulli (L e P D)) (sigmaRel (Witness J D)) g :=
    Wr.shift_reduction _ (quotientMove_onto e P)
  have hr : BorelReduction (bernoulli (L e P D)) (MulAction.orbitRel K X) (f ∘ g) :=
    ⟨h.1.comp hg.1,fun b a => (hg.2 b a).trans (h.2 _ _)⟩
  have hi : Injective (MonoidHom.inr (Layer e P) D) := fun _ _ he => congrArg Prod.snd he
  obtain ⟨π,hπ⟩ := finite_kernel _ hi hk (normal_right (Layer e P) D) _ hr
  have hker := Cover.kernel (simple_center J)
  have hn : NoFiniteNormal (L e P D) := prod_noFiniteNormal
    (layer_noFiniteNormal e P _ hker Cover.onto (simple_center J) simple_noFiniteNormal)
    simple_noFiniteNormal
  exact ⟨π,π.ker_eq_bot_iff.mp (hn _ π.normal_ker hπ)⟩

theorem no_free_target (hd : QuasiFinite D) (hk : Kazhdan D)
    (e : center (Cover.U J) ≃* FreeCentre)
    (f : Subgroup (Witness J D) → X) :
    ¬ BorelReduction (sigmaRel (Witness J D)) (MulAction.orbitRel K X) f := by
  intro h
  have := kazhdan_fg hd hk
  obtain ⟨P,hP⟩ := missed_layer e D K
  obtain ⟨π,hπ⟩ := layer_embedding hd hk e f h P
  apply hP π
  rw [π.ker_eq_bot_iff.mpr hπ]
  infer_instance

end
end IU1077
