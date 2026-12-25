import IUHaydonCylinders
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! The compatible integrals on the cylinder algebra give a single norm
one linear functional. Hahn–Banach extends it to the whole inverse limit. -/

open Set MeasureTheory
namespace Haydon
noncomputable section

variable {ι : Type} [LinearOrder ι] [Nonempty ι]
    {K : ι → Type} [∀ i, TopologicalSpace (K i)]
    (p : ∀ i j : ι, i ≤ j → C(K j, K i))
    [∀ i, MeasurableSpace (K i)]
    (μ : ∀ i, Measure (K i))

abbrev Cyl := (cylinders p).toSubmodule

theorem cyl_witness (f : Cyl p) :
    ∃ r : ℝ, ∃ i g, Factors p f.val i g ∧ r = ∫ x, g x ∂μ i := by
  obtain ⟨i,g,hg⟩ := f.property
  exact ⟨_, i, g, hg, rfl⟩

def cylValue (f : Cyl p) : ℝ := (cyl_witness p μ f).choose

variable [∀ i, BorelSpace (K i)] (hs : ∀ i, Function.Surjective (proj p i))
    (hμ : ∀ i j h, (μ j).map (p i j h) = μ i)

omit [Nonempty ι] in
include hμ in
theorem integral_later {i j : ι} (e : i ≤ j) (g : C(K i, ℝ)) :
    ∫ x, (g.comp (p i j e)) x ∂μ j = ∫ x, g x ∂μ i := by
  rw [← hμ i j e, integral_map (p i j e).continuous.aemeasurable
    g.continuous.aestronglyMeasurable]
  rfl

include hs hμ in
theorem cylValue_eq (f : Cyl p) {i : ι} (g : C(K i, ℝ)) (hg : Factors p f.val i g) :
    cylValue p μ f = ∫ x, g x ∂μ i := by
  obtain ⟨j, t, ht, he⟩ := (cyl_witness p μ f).choose_spec
  have h1 := le_max_left i j
  have h2 := le_max_right i j
  have et : t.comp (p j _ h2) = g.comp (p i _ h1) := by
    ext y
    obtain ⟨x, rfl⟩ := hs (max i j) y
    exact ((ht.later p h2) x).symm.trans ((hg.later p h1) x)
  unfold cylValue
  rw [he, ← integral_later p μ hμ h2 t, et, integral_later p μ hμ h1 g]

variable [∀ i, CompactSpace (K i)] [∀ i, IsProbabilityMeasure (μ i)]

def cylLinear : Cyl p →ₗ[ℝ] ℝ where
  toFun := cylValue p μ
  map_add' := by
    intro a b
    obtain ⟨i,g,hg⟩ := a.property
    obtain ⟨j,t,ht⟩ := b.property
    have h1 := hg.later p (le_max_left i j)
    have h2 := ht.later p (le_max_right i j)
    let u := g.comp (p i _ (le_max_left i j))
    let v := t.comp (p j _ (le_max_right i j))
    have h : Factors p (a+b).val (max i j) (u+v) :=
      fun x => congrArg₂ (· + ·) (h1 x) (h2 x)
    rw [cylValue_eq p μ hs hμ _ _ h, cylValue_eq p μ hs hμ _ u h1,
      cylValue_eq p μ hs hμ _ v h2]
    exact integral_add (u.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' := by
    intro r a
    obtain ⟨i,g,hg⟩ := a.property
    have h : Factors p (r • a).val i (r • g) := fun x => congrArg (r • ·) (hg x)
    rw [cylValue_eq p μ hs hμ _ _ h, cylValue_eq p μ hs hμ _ g hg]
    exact integral_smul r g

variable [∀ i, T2Space (K i)]

include hs hμ in
theorem cyl_bound (a : Cyl p) : ‖cylLinear p μ hs hμ a‖ ≤ 1 * ‖a‖ := by
  obtain ⟨i,g,hg⟩ := a.property
  change ‖cylValue p μ a‖ ≤ 1 * ‖a‖
  rw [cylValue_eq p μ hs hμ _ _ hg]
  have h (x : K i) : ‖g x‖ ≤ ‖a‖ := by
    obtain ⟨y, rfl⟩ := hs i x
    rw [← hg y]
    exact a.val.norm_coe_le_norm y
  simpa using (norm_integral_le_of_norm_le_const (μ := μ i) (f := g) (ae_of_all _ h))

include hs hμ in
theorem extend_integral :
    ∃ Φ : C(Limit p, ℝ) →L[ℝ] ℝ, ‖Φ‖ ≤ 1 ∧
      ∀ i (g : C(K i, ℝ)), Φ (g.comp (proj p i)) = ∫ x, g x ∂μ i := by
  let L := (cylLinear p μ hs hμ).mkContinuous 1 (cyl_bound p μ hs hμ)
  obtain ⟨Φ, hΦ, he⟩ := exists_extension_norm_eq (Cyl p) L
  refine ⟨Φ, he.le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _), fun i g => ?_⟩
  let a : Cyl p := ⟨g.comp (proj p i), i, g, fun _ => rfl⟩
  exact (hΦ a).trans (cylValue_eq p μ hs hμ a g (fun _ => rfl))

#print axioms extend_integral
end
end Haydon
