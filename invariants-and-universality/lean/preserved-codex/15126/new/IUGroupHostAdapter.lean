import IUGroupRoster
import IUGroupSignature
import IUPrinted15121ActualResidualOrdinaryHostCosts

/-!
# Ordinary group host families at two cardinal bounds

Both sides index actual hosts by the same type. The conversion changes
neither the underlying types nor the functions witnessing embeddings.
-/

open scoped Cardinal
open IU.Root.Ch17.JointGroups.Boundary
open InvariantsUniversality.ResidualDetector

namespace IUGroupPrinted

universe u

/-- Hosts satisfying the original identities, with ordinary group embeddings. -/
def GroupCoverFamily (E : Set (GroupWord × GroupWord)) (lam κ : Cardinal.{u})
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] : Prop :=
  (∀ i, GroupModels E (H i)) ∧ (∀ i, #(H i) ≤ κ) ∧
    ∀ (G : Type u) [Group G], GroupModels E G → #G ≤ lam →
      ∃ (i : I) (f : G →* H i), Function.Injective f

/-- The attainable cardinalities of ordinary group covers. -/
def GroupHostCosts (E : Set (GroupWord × GroupWord)) (lam κ : Cardinal.{u}) :
    Set Cardinal.{u} :=
  {n | ∃ (I : Type u) (H : I → Type u) (g : ∀ i, Group (H i)),
    #I = n ∧ @GroupCoverFamily E lam κ I H g}

/-- Either side may have operations recovered from equations, or the
public pointwise operations of an actual power. -/
theorem embeds_iff {X Y : Type u} [a : AlgebraOf gSig X] [b : AlgebraOf gSig Y]
    [Group X] [Group Y] (ha : a = groupAlgebra X) (hb : b = groupAlgebra Y) :
    (∃ f : Hom gSig X Y, Function.Injective f.toFun) ↔
      ∃ f : X →* Y, Function.Injective f := by
  subst a b
  exact injective_hom_iff

variable (E : Set (GroupWord × GroupWord)) (h : AllRF.{u} E)

/-- Equality of the two classes on groups, with a nonempty coordinate type. -/
theorem residual_iff_models (G : Type u) [Group G] :
    IsResidualOf gSig (roster E h) G ↔ GroupModels E G := by
  rw [models_iff_power E h G]
  exact exists_congr fun I => exists_congr fun _ =>
    embeds_iff rfl (pointwise_eq I (roster E h))

/-- Each coordinate is a homomorphism to the roster product. Pull the
actual equations back through their joint injection. -/
theorem residual_models_equations {X : Type u} [AlgebraOf gSig X]
    (hr : IsResidualOf gSig (roster E h) X) :
    ModelsEquations (groupEquations E) X := by
  have hm := models_iff.mpr (roster_models E h)
  obtain ⟨I, _, f, hf⟩ := hr
  intro q hq v
  apply hf
  funext i
  let p : Hom gSig X (roster E h) :=
    { toFun := fun x => f.toFun x i
      preserves := fun o a => congrFun (f.preserves o a) i }
  exact (Term.eval_hom p q.left v).trans
    ((hm q hq (fun j => p.toFun (v j))).trans (Term.eval_hom p q.right v).symm)

/-- Even for an arbitrary algebra, membership means exactly that its
given operations form a group model on that same carrier. -/
theorem residual_iff_group {X : Type u} [a : AlgebraOf gSig X] :
    IsResidualOf gSig (roster E h) X ↔
      ∃ g : Group X, a = @groupAlgebra X g ∧ @GroupModels E X g := by
  constructor
  · exact fun hr => recognize (residual_models_equations E h hr)
  · rintro ⟨g, ha, hm⟩
    subst a
    exact (residual_iff_models E h X).mpr hm

/-- Equality of all attainable cover sizes. No infinite cardinal
hypothesis or common upper bound is needed for this change of language. -/
theorem groupHostCosts_eq_residual (lam κ : Cardinal.{u}) :
    GroupHostCosts E lam κ = ResidualHostCosts (σ := gSig) (roster E h) lam κ := by
  ext n
  constructor
  · rintro ⟨I, H, g, hn, hm, hk, hc⟩
    let Y : I → ResidualCarrier gSig (roster E h) := fun i =>
      { Carrier := H i
        instAlgebra := groupAlgebra (H i)
        residual := (residual_iff_models E h (H i)).mpr (hm i) }
    refine ⟨I, Y, hn, hk, ?_⟩
    intro G a hr hl
    obtain ⟨gg, ha, hG⟩ := (residual_iff_group E h).mp hr
    obtain ⟨i, f, hf⟩ := hc G hG hl
    exact ⟨i, (embeds_iff (Y := H i) ha rfl).mpr ⟨f, hf⟩⟩
  · rintro ⟨I, Y, hn, hk, hc⟩
    choose g hg using fun i => (residual_iff_group E h).mp (Y i).residual
    refine ⟨I, fun i => (Y i).Carrier, g, hn, fun i => (hg i).2, hk, ?_⟩
    intro G gg hG hl
    obtain ⟨i, f, hf⟩ := hc G ((residual_iff_models E h G).mpr hG) hl
    exact ⟨i, (embeds_iff (X := G) rfl (hg i).1).mp ⟨f, hf⟩⟩

end IUGroupPrinted
