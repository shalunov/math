import Lipecki2013.Upper
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

def paste (h : RawMS m U) (x : Extensions (μ.restrict U) n)
    (y : Extensions (μ.restrict Uᶜ) n) : Extensions μ n :=
  ⟨plus x.raw y.raw,by
    intro E
    change x.raw.value (liftEvent n (show RawMS m E.1 from E.2)) +
      y.raw.value (liftEvent n (show RawMS m E.1 from E.2)) = μ E.1
    rw [value_base,value_base,@Measure.restrict_apply Ω m μ U E.1 E.2,
      @Measure.restrict_apply Ω m μ Uᶜ E.1 E.2]
    exact @measure_inter_add_sdiff Ω m μ U E.1 h⟩

theorem clip_paste (h : RawMS m U) (x : Extensions (μ.restrict U) n)
    (y : Extensions (μ.restrict Uᶜ) n) :
    clip h (paste h x y) = x ∧ clip h.compl (paste h x y) = y := by
  let B := liftEvent n h
  have ex : x.raw.value (flip B) = 0 := by
    change x.raw.value (liftEvent n (show RawMS m Uᶜ from h.compl)) = 0
    rw [value_base,@Measure.restrict_apply Ω m μ U Uᶜ h.compl,compl_inter_self,measure_empty]
  have ey : y.raw.value B = 0 := by
    unfold B
    rw [value_base,@Measure.restrict_apply Ω m μ Uᶜ U h,inter_compl_self,measure_empty]
  constructor
  · apply Subtype.ext
    apply FinitePositiveEventCharge.ext_value
    intro E
    change (slice x.raw B).value E + (slice y.raw B).value E = x.raw.value E
    rw [value_split x.raw B E,vanish x.raw ex,vanish y.raw ey]
  · apply Subtype.ext
    apply FinitePositiveEventCharge.ext_value
    intro E
    change (slice x.raw (flip B)).value E + (slice y.raw (flip B)).value E = y.raw.value E
    rw [value_split y.raw B E,vanish x.raw ex,vanish y.raw ey]

theorem clip_injective (h : RawMS m U) {x y : Extensions μ n}
    (e : clip h x = clip h y) (f : clip h.compl x = clip h.compl y) : x = y := by
  apply Subtype.ext
  apply FinitePositiveEventCharge.ext_value
  intro E
  change x.raw.value E = y.raw.value E
  rw [value_split x.raw (liftEvent n h) E,value_split y.raw (liftEvent n h) E]
  exact congrArg₂ (· + ·) (congrArg (fun z => z.raw.value E) e)
    (congrArg (fun z => z.raw.value E) f)

theorem clip_mix (h : RawMS m U) {x y z : Extensions μ n} {a b : ℝ≥0}
    (q : Family.Mix a b x y z) :
    Family.Mix a b (clip h x) (clip h y) (clip h z) :=
  fun E => q ⟨E.1 ∩ U,@MeasurableSet.inter Ω (m ⊔ n) _ _ E.2 (liftEvent n h).2⟩

theorem paste_extreme (h : RawMS m U) {x : Extensions (μ.restrict U) n}
    {y : Extensions (μ.restrict Uᶜ) n} (ex : Extreme x) (ey : Extreme y) :
    Extreme (paste h x y) := by
  intro v w a b ha hb s q
  have p := clip_mix h q
  have r := clip_mix h.compl q
  obtain ⟨u,t⟩ := clip_paste h x y
  rw [u] at p
  rw [t] at r
  obtain ⟨v₁,w₁⟩ := ex _ _ a b ha hb s p
  obtain ⟨v₂,w₂⟩ := ey _ _ a b ha hb s r
  exact ⟨clip_injective h (v₁.trans u.symm) (v₂.trans t.symm),
    clip_injective h (w₁.trans u.symm) (w₂.trans t.symm)⟩

theorem part_paste (h : RawMS m U) {x : Extensions (μ.restrict U) n}
    {y : Extensions (μ.restrict Uᶜ) n} (p : RawPurePositive x.raw) (ca : IsCA y) :
    part (paste h x y).raw = x.raw := by
  obtain ⟨v,e⟩ := ca
  apply @PurePart.eq Ω (m ⊔ n)
  refine ⟨p,v,fun E => ?_⟩
  rw [e]
  rfl

end Lipecki2013
