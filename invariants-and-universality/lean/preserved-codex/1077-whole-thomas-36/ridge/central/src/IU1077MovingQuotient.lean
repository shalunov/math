import IU1077LogCover
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

open InvariantsUniversality.RankCut
variable {J U D K : Type} [Group J] [Group U] [Group D] [Group K]
    [Infinite J] [IsSimpleGroup J] [Group.FG J] [Infinite D] [IsSimpleGroup D]

/-- Use a quotient of the universal cover to supply the layers. The
source of all the reductions stays the original restricted wreath product. -/
theorem layer_quotients (hd : QuasiFinite D) (hk : Kazhdan D)
    (p : U →* J) (onto : Surjective p) (ker : p.ker = Subgroup.center U)
    (e : Subgroup.center U ≃* FreeCentre) (v : Cover.U J →* U) (surj : Surjective v)
    [Group.FG U] [Countable K] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction K X] [MeasurableConstSMul K X] [IsCancelSMul K X]
    (f : Subgroup (Witness J D) → X) :
    ¬ BorelReduction (sigmaRel (Witness J D)) (MulAction.orbitRel K X) f := by
  intro red
  have := kazhdan_fg hd hk
  have : Group.IsPerfect J := simple_perfect
  have : Group.FG (Cover.U J) := Cover.fg
  apply IU1077FiniteKernelCountability.no_common_countable_host
    (fun P => L e P D) (fun _ => inferInstance)
    (fun P => prod_noFiniteNormal
      (layer_noFiniteNormal e P p ker onto (simple_center J) simple_noFiniteNormal)
      simple_noFiniteNormal)
    (fun P Q => separate e P p ker onto (simple_center J) (simple_center D) Q) K
  intro P
  have : Countable (L e P D) := countable_fg _
  let move := (quotientMove e P D).comp (v.prodMap (MonoidHom.id D))
  have h : Surjective move := by
    intro x
    obtain ⟨⟨u,d⟩,rfl⟩ := quotientMove_onto e P x
    obtain ⟨a,rfl⟩ := surj u
    exact ⟨(a,d),rfl⟩
  let g (b : Shots (L e P D)) := (Wr.lampsOn b).comap (Wr.push move)
  have hg : BorelReduction (bernoulli (L e P D)) (sigmaRel (Witness J D)) g :=
    Wr.shift_reduction move h
  have hr : BorelReduction (bernoulli (L e P D)) (MulAction.orbitRel K X) (f ∘ g) :=
    ⟨red.1.comp hg.1,fun b a => (hg.2 b a).trans (red.2 _ _)⟩
  exact finite_kernel (MonoidHom.inr (Layer e P) D) (fun _ _ he => congrArg Prod.snd he) hk
    (normal_right (Layer e P) D) _ hr

end
end IU1077
