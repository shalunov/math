import IUAppendixA21MeasureSwap

/-! Measured return-map descent on actual half-mass levels, and the
full downstream square-root criterion for the two-tower construction. -/

open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace IUAppendixA21MeasureReturn
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure IUAppendixA21MeasureSwap

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

private def tag (b : Bool) (x : X) : X × Bool := (x,b)
private def onLevel (b : Bool) (s : Set X) : Set (X × Bool) :=
  { z | z.2 = b ∧ z.1 ∈ s }

private theorem onLevel_meas (b : Bool) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (onLevel b s) :=
  (measurable_snd (measurableSet_singleton b)).inter (measurable_fst hs)

private theorem law_terms (μ : Measure X) (s : Set (X × Bool)) :
    towerLaw μ s =
      (2 : ℝ≥0∞)⁻¹ * μ (tag false ⁻¹' s) + (2 : ℝ≥0∞)⁻¹ * μ (tag true ⁻¹' s) := by
  change
    ((2 : ℝ≥0∞)⁻¹ • μ.map (tag false) + (2 : ℝ≥0∞)⁻¹ • μ.map (tag true)) s = _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h₀ : MeasurableEmbedding (tag (X := X) false) := measurableEmbedding_prod_mk_right false
  have h₁ : MeasurableEmbedding (tag (X := X) true) := measurableEmbedding_prod_mk_right true
  rw [h₀.map_apply,h₁.map_apply]

private theorem law_terms_ordered (μ : Measure X) (s : Set (X × Bool)) (b : Bool) :
    towerLaw μ s =
      (2 : ℝ≥0∞)⁻¹ * μ (tag b ⁻¹' s) + (2 : ℝ≥0∞)⁻¹ * μ (tag (!b) ⁻¹' s) := by
  cases b
  · exact law_terms μ s
  · exact (law_terms μ s).trans (add_comm _ _)

private theorem law_onLevel (μ : Measure X) (b : Bool) (s : Set X) :
    towerLaw μ (onLevel b s) = (2 : ℝ≥0∞)⁻¹ * μ s := by
  have hb : tag b ⁻¹' onLevel b s = s := by ext x; simp [tag,onLevel]
  have hn : tag (!b) ⁻¹' onLevel b s = ∅ := by
    ext x
    cases b <;> simp [tag,onLevel]
  rw [law_terms_ordered μ _ b, hb, hn, measure_empty, mul_zero, add_zero]

private theorem ae_read_level (μ : Measure X) (b : Bool) {p : X × Bool → Prop}
    (h : ∀ᵐ z ∂towerLaw μ, p z) : ∀ᵐ x ∂μ, p (x,b) := by
  rcases (ae_towerLaw_iff μ).mp h with ⟨l,r⟩
  cases b
  · exact l
  · exact r

omit [MeasurableSpace Y] in
private theorem ae_respects_level (μ : Measure X) (F : X × Bool → Y × Bool) (b d : Bool)
    (hl : F ⁻¹' level d =ᵐ[towerLaw μ] level b) :
    (∀ᵐ x ∂μ, (F (x,b)).2 = d) ∧ (∀ᵐ x ∂μ, (F (x,!b)).2 ≠ d) := by
  constructor
  · filter_upwards [ae_read_level μ b hl] with x hx
    simpa [level] using hx
  · filter_upwards [ae_read_level μ (!b) hl] with x hx
    cases b <;> simpa [level] using hx

/-- Exact measure preservation of the section cut out by a conjugator a.e. -/
theorem measured_level_read (μ : Measure X) (ν : Measure Y) (F : X × Bool → Y × Bool)
    (hF : MeasurePreserving F (towerLaw μ) (towerLaw ν)) (b d : Bool)
    (hl : F ⁻¹' level d =ᵐ[towerLaw μ] level b) :
    MeasurePreserving (fun x => (F (x,b)).1) μ ν := by
  let f := fun x : X => (F (x,b)).1
  have hf : Measurable f :=
    measurable_fst.comp (hF.measurable.comp (measurable_id.prodMk measurable_const))
  refine ⟨hf, ?_⟩
  obtain ⟨pos,neg⟩ := ae_respects_level μ F b d hl
  ext s hs
  rw [Measure.map_apply hf hs]
  have ep : tag b ⁻¹' (F ⁻¹' onLevel d s) =ᵐ[μ] f ⁻¹' s := by
    filter_upwards [pos] with x hx
    simp [tag,onLevel,f,hx]
  have en : tag (!b) ⁻¹' (F ⁻¹' onLevel d s) =ᵐ[μ] ∅ := by
    filter_upwards [neg] with x hx
    simp [tag,onLevel,hx]
  have eq := hF.measure_preimage (onLevel_meas d hs).nullMeasurableSet
  rw [law_terms_ordered μ _ b, measure_congr ep, measure_congr en, measure_empty,
    mul_zero, add_zero, law_onLevel] at eq
  exact (ENNReal.mul_right_inj (by simp) (by simp)).mp eq

omit [MeasurableSpace Y] in
private theorem tower_square_keeps_level (U : Auto Y Y) (d : Bool) :
    (fun z => tower U (tower U z)) ⁻¹' level d = level d := by
  ext z
  change (tower U (tower U z)).2 = d ↔ z.2 = d
  rw [tower_square]

omit [MeasurableSpace Y] in
private theorem ae_carries_square (T : Auto X X) (U : Auto Y Y) (μ : Measure X)
    (hT : Ergodic T μ) (F : X × Bool → Y × Bool)
    (hc : (F ∘ (tower T).toFun) =ᵐ[towerLaw μ] (tower U).toFun ∘ F) :
    (fun z => F (tower T (tower T z))) =ᵐ[towerLaw μ] fun z => tower U (tower U (F z)) :=
  ((tower_preserving T μ hT.toMeasurePreserving).quasiMeasurePreserving.ae_eq_comp hc).trans
    (hc.fun_comp (tower U).toFun)

theorem conjugator_matches_a_level (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ) (F : X × Bool → Y × Bool)
    (hF : MeasurePreserving F (towerLaw μ) (towerLaw ν))
    (hc : (F ∘ (tower T).toFun) =ᵐ[towerLaw μ] (tower U).toFun ∘ F) (d : Bool) :
    ∃ b : Bool, F ⁻¹' level d =ᵐ[towerLaw μ] level b := by
  have ht : MeasurableSet (level (X := Y) d) := measurable_snd (measurableSet_singleton d)
  have hp : (fun z => tower T (tower T z)) ⁻¹' (F ⁻¹' level d) =ᵐ[towerLaw μ] F ⁻¹' level d := by
    calc
      _ = (fun z => F (tower T (tower T z))) ⁻¹' level d := rfl
      _ =ᵐ[towerLaw μ] (fun z => tower U (tower U (F z))) ⁻¹' level d :=
        (ae_carries_square T U μ hT F hc).preimage (level d)
      _ = F ⁻¹' level d := by
        change F ⁻¹' ((fun z => tower U (tower U z)) ⁻¹' level d) = F ⁻¹' level d
        rw [tower_square_keeps_level]
  have hm := (hF.measure_preimage ht.nullMeasurableSet).trans (towerLaw_level ν d)
  rcases tower_square_invariant_events T μ hT (ht.preimage hF.measurable) hp with h | h | h | h
  · exact False.elim ((by simp : ((2 : ℝ≥0∞)⁻¹) ≠ 0)
      (hm.symm.trans ((measure_congr h).trans measure_empty)))
  · exact False.elim (ENNReal.one_half_lt_one.ne
      (hm.symm.trans ((measure_congr h).trans measure_univ)))
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The measured conjugator descends via the two-step maps on an actually
matched half-mass level, giving both base inverse laws almost everywhere. -/
theorem base_conjugacy_of_measured_towers (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ)
    (h : AEConjugate (tower T) (tower U) (towerLaw μ) (towerLaw ν)) :
    AEConjugate T U μ ν := by
  obtain ⟨F,G,hF,hG,gl,gr,com⟩ := h
  obtain ⟨b,hb⟩ := conjugator_matches_a_level T U μ ν hT F hF com false
  have hi : G ⁻¹' level b =ᵐ[towerLaw ν] level false := by
    have e := hG.quasiMeasurePreserving.preimage_ae_eq hb
    exact e.symm.trans (gr.preimage (level false))
  let f := fun x : X => (F (x,b)).1
  let g := fun y : Y => (G (y,false)).1
  have qf : MeasurePreserving f μ ν := measured_level_read μ ν F hF b false hb
  have qg : MeasurePreserving g ν μ := measured_level_read ν μ G hG false b hi
  have fpos := (ae_respects_level μ F b false hb).1
  have gpos := (ae_respects_level ν G false b hi).1
  refine ⟨f,g,qf,qg,?_,?_,?_⟩
  · have hingle := ae_read_level μ b gl
    filter_upwards [hingle,fpos] with x hx hfx
    have fx : (f x,false) = F (x,b) := Prod.ext rfl hfx.symm
    change (G (f x,false)).1 = x
    exact congrArg Prod.fst ((congrArg G fx).trans hx)
  · have hingle := ae_read_level ν false gr
    filter_upwards [hingle,gpos] with y hy hgy
    have gy : (g y,b) = G (y,false) := Prod.ext rfl hgy.symm
    change (F (g y,b)).1 = y
    exact congrArg Prod.fst ((congrArg F gy).trans hy)
  · have hh := ae_read_level μ b (ae_carries_square T U μ hT F com)
    filter_upwards [hh] with x hx
    rw [tower_square,tower_square] at hx
    exact congrArg Prod.fst hx

private def liftMap (f : X → Y) (z : X × Bool) : Y × Bool := (f z.1,z.2)

private theorem liftMap_mp {f : X → Y} {μ : Measure X} {ν : Measure Y}
    (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (liftMap f) (towerLaw μ) (towerLaw ν) := by
  have hm : Measurable (liftMap f) := (hf.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm,?_⟩
  change ((2 : ℝ≥0∞)⁻¹ • μ.map (tag false) + (2 : ℝ≥0∞)⁻¹ • μ.map (tag true)).map
    (liftMap f) = (2 : ℝ≥0∞)⁻¹ • ν.map (tag false) + (2 : ℝ≥0∞)⁻¹ • ν.map (tag true)
  have t₀ : Measurable (tag (X := X) false) := measurable_id.prodMk measurable_const
  have t₁ : Measurable (tag (X := X) true) := measurable_id.prodMk measurable_const
  have u₀ : Measurable (tag (X := Y) false) := measurable_id.prodMk measurable_const
  have u₁ : Measurable (tag (X := Y) true) := measurable_id.prodMk measurable_const
  rw [Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm t₀, Measure.map_map hm t₁]
  have a : liftMap f ∘ tag false = tag false ∘ f := rfl
  have b : liftMap f ∘ tag true = tag true ∘ f := rfl
  rw [a,b, ← Measure.map_map u₀ hf.measurable, ← Measure.map_map u₁ hf.measurable, hf.map_eq]

theorem measured_towers_of_base_conjugacy (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) (h : AEConjugate T U μ ν) :
    AEConjugate (tower T) (tower U) (towerLaw μ) (towerLaw ν) := by
  obtain ⟨f,g,hf,hg,l,r,c⟩ := h
  refine ⟨liftMap f,liftMap g,liftMap_mp hf,liftMap_mp hg,
    (ae_towerLaw_iff μ).mpr ⟨?_,?_⟩, (ae_towerLaw_iff ν).mpr ⟨?_,?_⟩,
    (ae_towerLaw_iff μ).mpr ⟨?_,?_⟩⟩
  · exact l.mono (fun x hx => congrArg (fun w => (w,false)) hx)
  · exact l.mono (fun x hx => congrArg (fun w => (w,true)) hx)
  · exact r.mono (fun y hy => congrArg (fun w => (w,false)) hy)
  · exact r.mono (fun y hy => congrArg (fun w => (w,true)) hy)
  · exact Eventually.of_forall (fun _ => rfl)
  · exact c.mono (fun x hx => congrArg (fun w => (w,false)) hx)

/-- The entire downstream square-root criterion on the original four fixed
levels. The remaining parts of Appendix A.2.1 are upstream or topological. -/
theorem doubled_tower_ae_square_iff_base_conjugate
    (T : Auto X X) (U : Auto Y Y) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ) (hU : Ergodic U ν) (hTi : Measurable T.invFun) :
    (∃ S : Sum (X × Bool) (Y × Bool) → Sum (X × Bool) (Y × Bool),
      MeasurePreserving S (disjointLaw (towerLaw μ) (towerLaw ν))
        (disjointLaw (towerLaw μ) (towerLaw ν)) ∧
      (fun z => S (S z)) =ᵐ[disjointLaw (towerLaw μ) (towerLaw ν)]
        disjoint (tower T) (tower U)) ↔ AEConjugate T U μ ν :=
  (doubled_tower_ae_square_iff_tower_conjugate T U μ ν hT hU hTi).trans
    ⟨base_conjugacy_of_measured_towers T U μ ν hT,
      measured_towers_of_base_conjugacy T U μ ν⟩

end IUAppendixA21MeasureReturn
