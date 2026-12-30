import FirstJump.Majorants.Family
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Differentiation along prefixes

For a continuous injective coding into tapes, the coordinate process of
prefix means is the bounded martingale of conditional expectations. This
also justifies a representative given by the limsup of the prefix values.
-/
noncomputable section
namespace FirstJump.Majorants
open Set Filter Topology TopologicalSpace MeasureTheory

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {code : Ω → ℕ → Bool} (hc : Continuous code)

def bits (code : Ω → ℕ → Bool) (n : ℕ) (x : Ω) : Fin n → Bool := fun i => code x i

omit [MeasurableSpace Ω] [BorelSpace Ω] in
include hc in
theorem bits_cont (n : ℕ) : Continuous (bits code n) :=
  continuous_pi fun i => (continuous_apply i.val).comp hc

def cell (n : ℕ) (x : Ω) : Clopens Ω :=
  ⟨bits code n ⁻¹' {bits code n x}, (isClopen_discrete _).preimage (bits_cont hc n)⟩

def filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := MeasurableSpace.comap (bits code n) inferInstance
  mono' := by
    intro n m h
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun a : Fin m → Bool => fun i : Fin n => a (i.castLE h))
      (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)) rfl
  le' n := (bits_cont hc n).measurable.comap_le

theorem filtration_sup [CompactSpace Ω] (hi : Function.Injective code) :
    (⨆ n, filtration hc n) = (inferInstance : MeasurableSpace Ω) := by
  apply le_antisymm (iSup_le (filtration hc).le)
  have hmeas : Measurable[⨆ n, filtration hc n] code := by
    let G := (filtration hc).seq
    let _ : MeasurableSpace Ω := ⨆ n, G n
    rw [measurable_pi_iff]
    intro n
    rw [measurable_iff_comap_le]
    refine le_trans ?_ (le_iSup G (n+1))
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun a : Fin (n+1) → Bool => a (Fin.last n)) (measurable_pi_apply _) rfl
  have h := hmeas.comap_le
  rwa [(hc.isClosedEmbedding hi).measurableEmbedding.comap_eq] at h

variable {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [BorelSpace Ω] in
private theorem cells_positive :
    ∀ᵐ x ∂ν, ∀ n, ν.real (cell hc n x : Set Ω) ≠ 0 := by
  refine ae_all_iff.mpr fun n => ?_
  have hp (a : Fin n → Bool) :
      ∀ᵐ x ∂ν, bits code n x = a → ν (bits code n ⁻¹' {a}) ≠ 0 := by
    by_cases h : ν (bits code n ⁻¹' {a}) = 0
    · have hn : ∀ᵐ x ∂ν, x ∉ bits code n ⁻¹' {a} := by
        rw [ae_iff]
        simp only [not_not]
        exact h
      filter_upwards [hn] with x hx
      exact fun he => (hx he).elim
    exact ae_of_all _ fun _ _ => h
  filter_upwards [ae_all_iff.mpr hp] with x hx
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr (hx (bits code n x) rfl)

variable {ι X : Type} [TopologicalSpace X] {cap : ι → ℝ}
    {B : ι → ((X × Cube) × Ω) → ℝ} (F : Family ν cap B) (i : ι) (z : F.L)

def Family.prefixMean (n : ℕ) (x : Ω) : ℝ :=
  (z.val.2 (F.coord (i,cell hc n x))).val

theorem Family.prefixMean_ae (n : ℕ) :
    F.prefixMean hc i z n =ᵐ[ν] ν[F.H i z | filtration hc n] := by
  let g := ν[F.H i z | filtration hc n]
  have hg : StronglyMeasurable[filtration hc n] g := stronglyMeasurable_condExp
  have hg' : g.FactorsThrough (bits code n) :=
    StronglyMeasurable.factorsThrough (f := bits code n) hg
  have hi : Integrable (F.H i z) ν := (Lp.memLp _).integrable (by norm_num)
  filter_upwards [cells_positive hc (ν := ν)] with x hx
  let s := (cell hc n x : Set Ω)
  have hs : MeasurableSet[filtration hc n] s :=
    (comap_measurable (bits code n)) (measurableSet_singleton _)
  apply mul_left_cancel₀ (hx n)
  calc
    _ = ∫ y in s, F.H i z y ∂ν := (F.means i z _).symm
    _ = ∫ y in s, g y ∂ν := (setIntegral_condExp ((filtration hc).le n) hi hs).symm
    _ = ∫ _ in s, g x ∂ν := setIntegral_congr_fun ((filtration hc).le n s hs)
      (fun _ hy => hg' hy)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

theorem Family.prefix_tendsto [CompactSpace Ω] (hinj : Function.Injective code) :
    ∀ᵐ x ∂ν, Tendsto (fun n => F.prefixMean hc i z n x) atTop (𝓝 (F.H i z x)) := by
  have hi : Integrable (F.H i z) ν := (Lp.memLp _).integrable (by norm_num)
  have hmeas : StronglyMeasurable[⨆ n, filtration hc n] (F.H i z : Ω → ℝ) := by
    rw [filtration_sup hc hinj]
    exact Lp.stronglyMeasurable _
  filter_upwards [hi.tendsto_ae_condExp (ℱ := filtration hc) hmeas,
    ae_all_iff.mpr (fun n => F.prefixMean_ae hc i z n)] with x hx h
  exact hx.congr (fun n => (h n).symm)

theorem Family.prefix_limsup [CompactSpace Ω] (hinj : Function.Injective code) :
    (fun x => limsup (fun n => F.prefixMean hc i z n x) atTop) =ᵐ[ν] F.H i z := by
  filter_upwards [F.prefix_tendsto hc i z hinj] with x hx
  exact hx.limsup_eq



theorem Family.prefix_martingale :
    Martingale (F.prefixMean hc i z) (filtration hc) ν := by
  constructor
  · intro n
    let C (a : Fin n → Bool) : Clopens Ω :=
      ⟨bits code n ⁻¹' {a}, (isClopen_discrete _).preimage (bits_cont hc n)⟩
    let g (a : Fin n → Bool) := (z.val.2 (F.coord (i,C a))).val
    have h : Measurable g := measurable_of_countable _
    exact (h.comp (comap_measurable (bits code n))).stronglyMeasurable
  · intro m n h
    exact (condExp_congr_ae (F.prefixMean_ae hc i z n)).trans
      ((condExp_condExp_of_le ((filtration hc).mono h) ((filtration hc).le n)).trans
        (F.prefixMean_ae hc i z m).symm)

omit [BorelSpace Ω] in
theorem Family.root :
    (z.val.2 (F.coord (i,⊤))).val ≤ cap i := by
  have e := F.means i z ⊤
  simp at e
  rw [← e]
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (F.norm₁ i z))

/-- The mean over a clopen parent is the arithmetic average over its two
equal-weight positive children. -/
theorem Family.children (s t : Clopens Ω)
    (hd : Disjoint (s : Set Ω) (t : Set Ω))
    (hp : 0 < ν.real (s : Set Ω)) (he : ν.real (s : Set Ω) = ν.real (t : Set Ω)) :
    (z.val.2 (F.coord (i,s ⊔ t))).val =
      ((z.val.2 (F.coord (i,s))).val + (z.val.2 (F.coord (i,t))).val) / 2 := by
  have hi : Integrable (F.H i z) ν := (Lp.memLp _).integrable (by norm_num)
  have ht := t.isClopen.isOpen.measurableSet
  have h := F.means i z (s ⊔ t)
  change (∫ w in (s : Set Ω) ∪ (t : Set Ω), F.H i z w ∂ν) =
    ν.real ((s : Set Ω) ∪ (t : Set Ω)) * _ at h
  rw [setIntegral_union hd ht hi.integrableOn hi.integrableOn, measureReal_union hd ht,
    F.means i z s, F.means i z t, ← he] at h
  apply mul_left_cancel₀ hp.ne'
  linarith

/-- The lower constraint on each recorded mean follows from domination a.e. -/
theorem Family.lower (hlsc : LowerSemicontinuous (B i))
    (hb : ∀ a, B i a ∈ Icc 0 1) (s : Clopens Ω) :
    (∫ w in (s : Set Ω), B i (z.val,w) ∂ν) ≤
      ν.real (s : Set Ω) * (z.val.2 (F.coord (i,s))).val := by
  rw [← F.means]
  have hi : Integrable (F.H i z) ν := (Lp.memLp _).integrable (by norm_num)
  have hm : Measurable (fun w => B i (z.val,w)) :=
    (hlsc.comp (continuous_const.prodMk continuous_id)).measurable
  exact setIntegral_mono_ae (Approx.integ_of_bounds hm (fun _ => hb _))
    hi.integrableOn (F.dominates i z)

end FirstJump.Majorants
