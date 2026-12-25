import BTGroupCases
import BGLookup

/-! Measurable equality on the lower charts, and the two central-value
graphs for multiplying and inverting the chosen representatives. -/
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks
open _root_.Blocks.Names Cardinal

variable {T : Set Law} {n : ℕ} {D : Type} [CommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (Ω : Set (Profile T n ℵ₀ Labels D))
    (e : ℝ ≃ᵐ Labels) (w : ∀ m, ℕ → Local T ℵ₀ m)
    (h : ∀ {m}, ∀ x : Local T ℵ₀ m, MeasOpt (fun v : Fin m → Labels =>
      lookup Ω (expand T ℵ₀ v x)))
include h

theorem charted_donor {X : Type} [MeasurableSpace X]
    {f : X → F T ℵ₀ Labels} (hf : Charted f) {d : X → D} (md : Measurable d) :
    MeasurableSet {x | letters Ω (f x) = donor Ω (d x)} := by
  refine hf.test (fun x y => letters Ω y = donor Ω (d x)) ?_
  intro j a v mv
  simp only [← lookup_iff]
  exact ((h a).comp mv).eq (MeasOpt.some md)

omit [StandardBorelSpace D] in
theorem charted_lower {X : Type} [MeasurableSpace X] {f g : X → F T ℵ₀ Labels}
    (hf : Charted f) (hg : Charted g) :
    MeasurableSet {x | lower Ω (f x) = lower Ω (g x)} := by
  have ht := (hf.mul hg.inv).test (fun _ y => lookup Ω y ≠ none)
    (fun a v mv => ((h a).comp mv).bit)
  simpa only [lookup_lower,map_mul,map_inv,mul_inv_eq_one] using ht

theorem group_tests :
    _root_.Blocks.Names.Test (chart Ω e w) ∧
    MeasurableSet {p : (RawName × RawName) × RawName × D |
      rep Ω e w p.1.1 * rep Ω e w p.1.2 * (rep Ω e w p.2.1)⁻¹ = donor Ω p.2.2} ∧
    MeasurableSet {p : RawName × RawName × D |
      (rep Ω e w p.1)⁻¹ * (rep Ω e w p.2.1)⁻¹ = donor Ω p.2.2} := by
  refine ⟨?_,?_,?_⟩
  · intro m l i j
    exact charted_lower Ω h (Charted.fixed e (w m i) measurable_fst)
      (Charted.fixed e (w l j) measurable_snd)
  · let X := (RawName × RawName) × RawName × D
    have hx := Charted.raw e w (u := fun p : X => p.1.1) measurable_fst.fst
    have hy := Charted.raw e w (u := fun p : X => p.1.2) measurable_fst.snd
    have hz := Charted.raw e w (u := fun p : X => p.2.1) measurable_snd.fst
    have hm := charted_donor Ω h ((hx.mul hy).mul hz.inv)
      (d := fun p => p.2.2) measurable_snd.snd
    simpa only [rep,map_mul,map_inv] using hm
  · let X := RawName × RawName × D
    have hx := Charted.raw e w (u := fun p : X => p.1) measurable_fst
    have hy := Charted.raw e w (u := fun p : X => p.2.1) measurable_snd.fst
    have hm := charted_donor Ω h (hx.inv.mul hy.inv)
      (d := fun p => p.2.2) measurable_snd.snd
    simpa only [rep,map_mul,map_inv] using hm

end InvariantsUniversality.Deletion.EquationalGroups.Blocks
