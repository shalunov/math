import A21WeakAut
open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
set_option linter.style.haveILetI false
noncomputable section
namespace A21Weak
variable {X Z : Type*} [MeasurableSpace X] [TopologicalSpace Z]
theorem continuous_aeAut_iff_preimage {μ : Measure X} [IsFiniteMeasure μ] (F : Z → AEPair μ) :
    (@Continuous Z (AeAut μ) inferInstance (weakTopology μ) (fun z => Quotient.mk _ (F z))) ↔
    ∀ z (A : MeasEvent X),
      Tendsto (fun t => μ (((F t).f ⁻¹' A.1) ∆ ((F z).f ⁻¹' A.1))) (𝓝 z) (𝓝 0) := by
  refine ⟨?_, continuous_aeAut_of_preimage F⟩
  intro hc z A
  have hprod := continuous_induced_rng.1 hc
  let B : MeasEvent X := ⟨(F z).f ⁻¹' A.1, (F z).mf.measurable A.2⟩
  have hread := (continuous_pi_iff.1 hprod (A,B)).tendsto z
  have hinter : Tendsto (fun t => μ.real (B.1 ∩ (F t).f ⁻¹' A.1)) (𝓝 z) (𝓝 (μ.real A.1)) := by
    change Tendsto (fun t => μ.real (B.1 ∩ (F t).f ⁻¹' A.1)) (𝓝 z)
      (𝓝 (μ.real (B.1 ∩ (F z).f ⁻¹' A.1))) at hread
    have hB : μ.real (B.1 ∩ (F z).f ⁻¹' A.1) = μ.real A.1 := by
      change μ.real (((F z).f ⁻¹' A.1) ∩ ((F z).f ⁻¹' A.1)) = μ.real A.1
      rw [inter_self, measureReal_def, (F z).mf.measure_preimage A.2.nullMeasurableSet]
      rfl
    rwa [hB] at hread
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top μ _) ENNReal.zero_ne_top).mp
  rw [ENNReal.toReal_zero]
  change Tendsto (fun t => μ.real (((F t).f ⁻¹' A.1) ∆ B.1)) (𝓝 z) (𝓝 0)
  have H (t : Z) : μ.real (((F t).f ⁻¹' A.1) ∆ B.1) =
      2 * μ.real A.1 - 2 * μ.real (B.1 ∩ ((F t).f ⁻¹' A.1)) := by
    let C : Set X := (F t).f ⁻¹' A.1
    have hC : MeasurableSet C := (F t).mf.measurable A.2
    have hCm : μ.real C = μ.real A.1 := by
      rw [measureReal_def, show μ C = μ A.1 from (F t).mf.measure_preimage A.2.nullMeasurableSet]
      rfl
    have hBm : μ.real B.1 = μ.real A.1 := by
      rw [measureReal_def, show μ B.1 = μ A.1 from (F z).mf.measure_preimage A.2.nullMeasurableSet]
      rfl
    change μ.real (C ∆ B.1) = _
    rw [measureReal_symmDiff_eq hC B.2]
    have h₁ := measureReal_sdiff_add_inter (μ := μ) (s := C) B.2
    have h₂ := measureReal_sdiff_add_inter (μ := μ) (s := B.1) hC
    rw [inter_comm C B.1, hCm] at h₁
    rw [hBm] at h₂
    linarith
  simp_rw [H]
  simpa using (tendsto_const_nhds (x := 2 * μ.real A.1)).sub (hinter.const_mul 2)
#print axioms continuous_aeAut_iff_preimage

def AEPair.comp {μ : Measure X} (T S : AEPair μ) : AEPair μ where
  f := T.f ∘ S.f
  g := S.g ∘ T.g
  mf := T.mf.comp S.mf
  mg := S.mg.comp T.mg
  left := by
    filter_upwards [S.mf.quasiMeasurePreserving.ae T.left, S.left] with x h₁ h₂
    change T.g (T.f (S.f x)) = S.f x at h₁
    change S.g (S.f x) = x at h₂
    change S.g (T.g (T.f (S.f x))) = x
    rw [h₁,h₂]
  right := by
    filter_upwards [T.mg.quasiMeasurePreserving.ae S.right, T.right] with x h₁ h₂
    change S.f (S.g (T.g x)) = T.g x at h₁
    change T.f (T.g x) = x at h₂
    change T.f (S.f (S.g (T.g x))) = x
    rw [h₁,h₂]

def aeComp {μ : Measure X} : AeAut μ → AeAut μ → AeAut μ :=
  Quotient.map₂ AEPair.comp (by
    intro T T' hT S S' hS
    change (T.f =ᵐ[μ] T'.f) ∧ (T.g =ᵐ[μ] T'.g) at hT
    change (S.f =ᵐ[μ] S'.f) ∧ (S.g =ᵐ[μ] S'.g) at hS
    change (T.f ∘ S.f =ᵐ[μ] T'.f ∘ S'.f) ∧ (S.g ∘ T.g =ᵐ[μ] S'.g ∘ T'.g)
    constructor
    · filter_upwards [S.mf.quasiMeasurePreserving.ae hT.1, hS.1] with x h₁ h₂
      change T.f (S.f x) = T'.f (S.f x) at h₁
      exact h₁.trans (congrArg T'.f h₂)
    · filter_upwards [T.mg.quasiMeasurePreserving.ae hS.2, hT.2] with x h₁ h₂
      change S.g (T.g x) = S'.g (T.g x) at h₁
      exact h₁.trans (congrArg S'.g h₂))

theorem aeComp_mk {μ : Measure X} (T S : AEPair μ) :
    aeComp (Quotient.mk _ T) (Quotient.mk _ S) = Quotient.mk _ (T.comp S) := rfl

theorem continuous_aeComp {μ : Measure X} [IsFiniteMeasure μ] :
    letI := weakTopology μ
    Continuous (fun p : AeAut μ × AeAut μ => aeComp p.1 p.2) := by
  letI := weakTopology μ
  let U := fun p : AeAut μ × AeAut μ => p.1.out
  let V := fun p : AeAut μ × AeAut μ => p.2.out
  have hU : Continuous (fun p => Quotient.mk (aeAutSetoid μ) (U p)) := by
    simpa [U,Quotient.out_eq] using (continuous_fst : Continuous (Prod.fst : AeAut μ × AeAut μ → AeAut μ))
  have hV : Continuous (fun p => Quotient.mk (aeAutSetoid μ) (V p)) := by
    simpa [V,Quotient.out_eq] using (continuous_snd : Continuous (Prod.snd : AeAut μ × AeAut μ → AeAut μ))
  have C : Continuous (fun p => Quotient.mk (aeAutSetoid μ) ((U p).comp (V p))) := by
    apply continuous_aeAut_of_preimage
    intro p A
    let B : MeasEvent X := ⟨(U p).f ⁻¹' A.1, (U p).mf.measurable A.2⟩
    have h₁ := (continuous_aeAut_iff_preimage U).1 hU p A
    have h₂ := (continuous_aeAut_iff_preimage V).1 hV p B
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
      (h := fun q => μ (((U q).f ⁻¹' A.1) ∆ B.1) + μ (((V q).f ⁻¹' B.1) ∆ ((V p).f ⁻¹' B.1)))
      tendsto_const_nhds (by simpa [B] using h₁.add h₂) (fun _ => bot_le)
    intro q
    change μ (((V q).f ⁻¹' ((U q).f ⁻¹' A.1)) ∆ ((V p).f ⁻¹' B.1)) ≤ _
    refine (measure_symmDiff_le _ ((V q).f ⁻¹' B.1) _).trans ?_
    rw [← Set.preimage_symmDiff,
      (V q).mf.measure_preimage (((U q).mf.measurable A.2).symmDiff B.2).nullMeasurableSet]
  have HE (p : AeAut μ × AeAut μ) : Quotient.mk (aeAutSetoid μ) ((U p).comp (V p)) = aeComp p.1 p.2 := by
    rw [← aeComp_mk]
    simp [U,V,Quotient.out_eq]
  exact C.congr HE

theorem continuous_aeSquare {μ : Measure X} [IsFiniteMeasure μ] :
    @Continuous (AeAut μ) (AeAut μ) (weakTopology μ) (weakTopology μ) (fun p => aeComp p p) := by
  letI := weakTopology μ
  exact continuous_aeComp.comp (continuous_id.prodMk continuous_id)
#print axioms continuous_aeSquare
end A21Weak
