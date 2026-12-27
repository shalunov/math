import A21WeakGroupRoot

/-! The two genuine tower components of the fixed transported interval action. -/

open Set Filter MeasureTheory Function
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure
open scoped ENNReal

noncomputable section
namespace A21Weak

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure TowerComponent (R : X × Bool → X × Bool) (μ : Measure (X × Bool))
    (S : UnitI → UnitI) (ν : Measure UnitI) where
  forward : X × Bool → UnitI
  backward : UnitI → X × Bool
  forward_mp : MeasurePreserving forward μ ν
  backward_mp : MeasurePreserving backward ν μ
  left : (backward ∘ forward) =ᵐ[μ] id
  right : (forward ∘ backward) =ᵐ[ν] id
  intertwine : (S ∘ forward) =ᵐ[μ] forward ∘ R

structure TwoHalfTowerComponents (T U : Auto X X) (μ : Measure X) (S : UnitI → UnitI) where
  leftSet : Set UnitI
  rightSet : Set UnitI
  left_measurable : MeasurableSet leftSet
  right_measurable : MeasurableSet rightSet
  right_complement : rightSet = leftSetᶜ
  left_half : intervalVol leftSet = (2 : ℝ≥0∞)⁻¹
  right_half : intervalVol rightSet = (2 : ℝ≥0∞)⁻¹
  left_invariant : S ⁻¹' leftSet =ᵐ[intervalVol] leftSet
  right_invariant : S ⁻¹' rightSet =ᵐ[intervalVol] rightSet
  leftLaw : Measure UnitI
  rightLaw : Measure UnitI
  left_restriction : intervalVol.restrict leftSet = (2 : ℝ≥0∞)⁻¹ • leftLaw
  right_restriction : intervalVol.restrict rightSet = (2 : ℝ≥0∞)⁻¹ • rightLaw
  left_probability : IsProbabilityMeasure leftLaw
  right_probability : IsProbabilityMeasure rightLaw
  left_ergodic : Ergodic S leftLaw
  right_ergodic : Ergodic S rightLaw
  left_tower : TowerComponent (tower T) (towerLaw μ) S leftLaw
  right_tower : TowerComponent (tower U) (towerLaw μ) S rightLaw
  exhaustive : ∀ {A : Set UnitI}, MeasurableSet A → S ⁻¹' A =ᵐ[intervalVol] A →
    A =ᵐ[intervalVol] ∅ ∨ A =ᵐ[intervalVol] univ ∨
      A =ᵐ[intervalVol] leftSet ∨ A =ᵐ[intervalVol] rightSet

private theorem ergodic_of_ae_factor {R : X → X} {S : Y → Y} {F : X → Y}
    {μ : Measure X} {ν : Measure Y}
    (hR : Ergodic R μ) (hF : MeasurePreserving F μ ν) (hS : Measurable S)
    (h : S ∘ F =ᵐ[μ] F ∘ R) : Ergodic S ν := by
  have p : MeasurePreserving S ν ν := ⟨hS, by
    calc
      ν.map S = μ.map (S ∘ F) := by
        rw [← hF.map_eq, Measure.map_map hS hF.measurable]
      _ = μ.map (F ∘ R) := Measure.map_congr h
      _ = ν := by
        rw [← Measure.map_map hF.measurable hR.toMeasurePreserving.measurable,
          hR.toMeasurePreserving.map_eq,hF.map_eq]⟩
  refine Ergodic.of_preimage_eq p ?_
  intro A hA inv
  rw [← hF.aeconst_preimage hA.nullMeasurableSet]
  apply hR.toPreErgodic.aeconst_set (hA.preimage hF.measurable).nullMeasurableSet
  calc
    _ = (F ∘ R) ⁻¹' A := rfl
    _ =ᵐ[μ] (S ∘ F) ⁻¹' A := h.symm.preimage A
    _ = F ⁻¹' A := by rw [preimage_comp, inv]

private theorem inlEmb : MeasurableEmbedding (@Sum.inl X Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩

private theorem inrEmb : MeasurableEmbedding (@Sum.inr X Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

private theorem restrictLeft (μ : Measure X) (ν : Measure Y) :
    (disjointLaw μ ν).restrict leftSector = (2 : ℝ≥0∞)⁻¹ • μ.map Sum.inl := by
  have L : Sum.inl ⁻¹' (leftSector : Set (Sum X Y)) = univ := by ext x; simp [leftSector]
  have R : Sum.inr ⁻¹' (leftSector : Set (Sum X Y)) = ∅ := by ext x; simp [leftSector]
  simp only [disjointLaw, Measure.restrict_add, Measure.restrict_smul,
    inlEmb.restrict_map, inrEmb.restrict_map, L,R, Measure.restrict_univ, Measure.restrict_empty,
    Measure.map_zero, smul_zero, add_zero]

private theorem restrictRight (μ : Measure X) (ν : Measure Y) :
    (disjointLaw μ ν).restrict rightSector = (2 : ℝ≥0∞)⁻¹ • ν.map Sum.inr := by
  have L : Sum.inl ⁻¹' (rightSector : Set (Sum X Y)) = ∅ := by ext x; simp [rightSector]
  have R : Sum.inr ⁻¹' (rightSector : Set (Sum X Y)) = univ := by ext x; simp [rightSector]
  simp only [disjointLaw, Measure.restrict_add, Measure.restrict_smul,
    inlEmb.restrict_map, inrEmb.restrict_map, L,R, Measure.restrict_univ, Measure.restrict_empty,
    Measure.map_zero, smul_zero, zero_add]

private def componentIso {R : X × Bool → X × Bool} {S : UnitI → UnitI}
    {μ : Measure (X × Bool)} (F : X × Bool → UnitI) (G : UnitI → X × Bool)
    (hF : Measurable F) (hG : Measurable G) (hl : G ∘ F =ᵐ[μ] id)
    (hi : S ∘ F =ᵐ[μ] F ∘ R) :
    TowerComponent R μ S (μ.map F) where
  forward := F
  backward := G
  forward_mp := hF.measurePreserving μ
  backward_mp := ⟨hG, by rw [Measure.map_map hG hF, Measure.map_congr hl, Measure.map_id]⟩
  left := hl
  right := by
    apply (MeasureTheory.ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (hF.comp hG) measurable_id)).mpr
    exact hl.mono (fun x h => congrArg F h)
  intertwine := hi

private theorem nonempty_prob (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  classical
  by_contra h
  have e : (univ : Set X) = ∅ := by ext x; exact (h ⟨x⟩).elim
  have t : μ univ = 0 := by rw [e, measure_empty]
  rw [measure_univ] at t
  exact one_ne_zero t

set_option maxHeartbeats 900000 in
private theorem transport_components_aux (μ : Measure X) [IsProbabilityMeasure μ]
    (T U₀ : Auto X X) (hT : Ergodic T μ) (hI : Ergodic U₀ μ)
    (S : UnitI → UnitI) (sx : Measurable S)
    (E : PaperCarrier X → UnitI) (Q : UnitI → PaperCarrier X)
    (hE : MeasurePreserving E (paperLaw μ) intervalVol)
    (hQ : MeasurePreserving Q intervalVol (paperLaw μ))
    (hEQ : LeftInverse E Q) (hQE : Q ∘ E =ᵐ[paperLaw μ] id)
    (com : S ∘ E =ᵐ[paperLaw μ] E ∘ (disjoint (tower T) (tower U₀)).toFun)
    (comQ : Q ∘ S =ᵐ[intervalVol] (disjoint (tower T) (tower U₀)).toFun ∘ Q) :
    Nonempty (TwoHalfTowerComponents T U₀ μ S) := by
  let τ := towerLaw μ
  let m := paperLaw μ
  let R := tower T
  let U := tower U₀
  let V := disjoint R U
  let L : Set (PaperCarrier X) := leftSector
  let W : Set (PaperCarrier X) := rightSector
  have LW : W = Lᶜ := by
    ext z
    cases z <;> simp [L,W,leftSector,rightSector]
  have lM : MeasurableSet L := inlEmb.measurableSet_range
  have wM : MeasurableSet W := inrEmb.measurableSet_range
  have VfixL : V ⁻¹' L = L := by
    ext z
    cases z with
    | inl x => change Sum.inl (R x) ∈ L ↔ Sum.inl x ∈ L; simp [L,leftSector]
    | inr y => change Sum.inr (U y) ∈ L ↔ Sum.inr y ∈ L; simp [L,leftSector]
  have VfixW : V ⁻¹' W = W := by rw [LW,preimage_compl,VfixL]
  let FL := E ∘ Sum.inl
  let FW := E ∘ Sum.inr
  have FLm : Measurable FL := hE.measurable.comp measurable_inl
  have FWm : Measurable FW := hE.measurable.comp measurable_inr
  let a : X := Classical.choice (nonempty_prob μ)
  let BL := (Sum.elim id (fun _ => (a,false))) ∘ Q
  let BW := (Sum.elim (fun _ => (a,false)) id) ∘ Q
  have BLm : Measurable BL := (measurable_id.sumElim measurable_const).comp hQ.measurable
  have BWm : Measurable BW := (measurable_const.sumElim measurable_id).comp hQ.measurable
  have iL : BL ∘ FL =ᵐ[τ] id := by
    have w := ((ae_disjointLaw_iff τ τ).mp hQE).1
    exact w.mono (fun x hx => congrArg (Sum.elim id (fun _ => (a,false))) hx)
  have iW : BW ∘ FW =ᵐ[τ] id := by
    have w := ((ae_disjointLaw_iff τ τ).mp hQE).2
    exact w.mono (fun x hx => congrArg (Sum.elim (fun _ => (a,false)) id) hx)
  have cL : S ∘ FL =ᵐ[τ] FL ∘ R := ((ae_disjointLaw_iff τ τ).mp com).1
  have cW : S ∘ FW =ᵐ[τ] FW ∘ U := ((ae_disjointLaw_iff τ τ).mp com).2
  let CL := Q ⁻¹' L
  let CW := Q ⁻¹' W
  let leftNorm := τ.map FL
  let rightNorm := τ.map FW
  have qfixed (B : Set (PaperCarrier X)) (p : V ⁻¹' B = B) :
      S ⁻¹' (Q ⁻¹' B) =ᵐ[intervalVol] Q ⁻¹' B := by
    calc
      _ = (Q ∘ S) ⁻¹' B := rfl
      _ =ᵐ[intervalVol] (V ∘ Q) ⁻¹' B := comQ.preimage B
      _ = Q ⁻¹' B := by rw [preimage_comp,p]
  have restr (B : Set (PaperCarrier X)) (hB : MeasurableSet B) :
      intervalVol.restrict (Q ⁻¹' B) = (m.restrict B).map E := by
    have idB : E ⁻¹' (Q ⁻¹' B) =ᵐ[m] B := hQE.preimage B
    have h := (hE.restrict_preimage (hB.preimage hQ.measurable)).map_eq
    rw [Measure.restrict_congr_set idB] at h
    exact h.symm
  have LR : intervalVol.restrict CL = (2 : ℝ≥0∞)⁻¹ • leftNorm := by
    rw [show CL = Q ⁻¹' L from rfl, restr L lM]
    rw [show m.restrict L = (2 : ℝ≥0∞)⁻¹ • τ.map Sum.inl from restrictLeft τ τ,
      Measure.map_smul _ (hE.measurable.aemeasurable : AEMeasurable E (τ.map Sum.inl)),
      Measure.map_map hE.measurable measurable_inl]
  have WR : intervalVol.restrict CW = (2 : ℝ≥0∞)⁻¹ • rightNorm := by
    rw [show CW = Q ⁻¹' W from rfl, restr W wM]
    rw [show m.restrict W = (2 : ℝ≥0∞)⁻¹ • τ.map Sum.inr from restrictRight τ τ,
      Measure.map_smul _ (hE.measurable.aemeasurable : AEMeasurable E (τ.map Sum.inr)),
      Measure.map_map hE.measurable measurable_inr]
  have epL : Ergodic R τ := tower_ergodic _ μ hT
  have epW : Ergodic U τ := tower_ergodic _ μ hI
  refine ⟨{
    leftSet := CL, rightSet := CW
    left_measurable := lM.preimage hQ.measurable
    right_measurable := wM.preimage hQ.measurable
    right_complement := by change Q ⁻¹' W = (Q ⁻¹' L)ᶜ; rw [LW,preimage_compl]
    left_half := (hQ.measure_preimage lM.nullMeasurableSet).trans (disjointLaw_two_half_sectors τ τ).1
    right_half := (hQ.measure_preimage wM.nullMeasurableSet).trans (disjointLaw_two_half_sectors τ τ).2
    left_invariant := qfixed L VfixL
    right_invariant := qfixed W VfixW
    leftLaw := leftNorm, rightLaw := rightNorm
    left_restriction := LR, right_restriction := WR
    left_probability := ⟨by change (τ.map FL) univ = 1; rw [Measure.map_apply FLm MeasurableSet.univ,preimage_univ,measure_univ]⟩
    right_probability := ⟨by change (τ.map FW) univ = 1; rw [Measure.map_apply FWm MeasurableSet.univ,preimage_univ,measure_univ]⟩
    left_ergodic := ergodic_of_ae_factor epL (FLm.measurePreserving τ) sx cL
    right_ergodic := ergodic_of_ae_factor epW (FWm.measurePreserving τ) sx cW
    left_tower := componentIso FL BL FLm BLm iL cL
    right_tower := componentIso FW BW FWm BWm iW cW
    exhaustive := ?_ }⟩
  intro A hA h
  have pr : V ⁻¹' (E ⁻¹' A) =ᵐ[m] E ⁻¹' A := by
    calc
      _ = (E ∘ V) ⁻¹' A := rfl
      _ =ᵐ[m] (S ∘ E) ⁻¹' A := com.symm.preimage A
      _ =ᵐ[m] E ⁻¹' A := hE.quasiMeasurePreserving.preimage_ae_eq h
  have read (B : Set (PaperCarrier X)) (hb : E ⁻¹' A =ᵐ[m] B) :
      A =ᵐ[intervalVol] Q ⁻¹' B := by
    have ent : Q ⁻¹' (E ⁻¹' A) = A := by
      ext y
      change E (Q y) ∈ A ↔ y ∈ A
      rw [hEQ]
    rw [← ent]
    exact hQ.quasiMeasurePreserving.preimage_ae_eq hb
  rcases disjoint_invariant_events R U τ τ epL epW (hA.preimage hE.measurable) pr with k | k | k | k
  · left; simpa only [preimage_empty] using read ∅ k
  · right; left; simpa only [preimage_univ] using read univ k
  · exact Or.inr (Or.inr (Or.inl (read L k)))
  · exact Or.inr (Or.inr (Or.inr (read W k)))


set_option maxHeartbeats 450000 in
/-- Uses the same e/q and the same tagged action as the weak-topology theorem.
Both ergodic components are exactly the transported towers, not just
invariant sectors carrying the right mass. -/
theorem transported_towers_exact_components (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (hT : Ergodic T μ) (hI : Ergodic T.symm μ)
    (e : Fin 4 × X → UnitI) (q : UnitI → Fin 4 × X)
    (he : MeasurePreserving e (law μ) intervalVol)
    (hq : MeasurePreserving q intervalVol (law μ))
    (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law μ] id) :
    Nonempty (TwoHalfTowerComponents (equivAsAuto T) (equivAsAuto T.symm) μ
      ((tagAuto μ printedTag (printedFibres T) (printed_fibres_preserving
        hT.toMeasurePreserving hI.toMeasurePreserving) (printed_fibres_symm_preserving
        hT.toMeasurePreserving hI.toMeasurePreserving)).transported e q he hq heq hqe).f) := by
  let τ := towerLaw μ
  let m := paperLaw μ
  let R := tower (equivAsAuto T)
  let U := tower (equivAsAuto T.symm)
  let V := disjoint R U
  let K := tagAuto μ printedTag (printedFibres T) (printed_fibres_preserving
    hT.toMeasurePreserving hI.toMeasurePreserving) (printed_fibres_symm_preserving
    hT.toMeasurePreserving hI.toMeasurePreserving)
  let S := (K.transported e q he hq heq hqe).f
  let E := e ∘ paperTag
  let Q := tagPaper ∘ q
  have hp := preserves_paperTag μ
  have hE : MeasurePreserving E m intervalVol := he.comp hp
  have hQ : MeasurePreserving Q intervalVol m :=
    (MeasurePreserving.symm (paperTagEquiv (X := X)) hp).comp hq
  have hEQ : LeftInverse E Q := fun y => by
    change e (paperTag (tagPaper (q y))) = y
    rw [paperTag_right, heq]
  have hQE : Q ∘ E =ᵐ[m] id := by
    have w := hp.quasiMeasurePreserving.ae hqe
    filter_upwards [w] with z hz
    change q (e (paperTag z)) = paperTag z at hz
    change tagPaper (q (e (paperTag z))) = z
    rw [hz,paperTag_left]
  have formula (z : UnitI) : S z = E (V (Q z)) := by
    change e (skew printedTag (fun i => printedFibres T i) (q z)) =
      e (paperTag (V (tagPaper (q z))))
    rw [actual_towers_relabel T, paperTag_right]
  have com : S ∘ E =ᵐ[m] E ∘ V := by
    filter_upwards [hQE] with z hz
    change Q (E z) = z at hz
    change S (E z) = E (V z)
    rw [formula,hz]
  have comQ : Q ∘ S =ᵐ[intervalVol] V ∘ Q := by
    have e₁ : MeasurePreserving (V ∘ Q) intervalVol m := by
      have h : V = tagPaper ∘ K.f ∘ paperTag := by
        funext z
        change V z = tagPaper (skew printedTag (fun i => printedFibres T i) (paperTag z))
        rw [← actual_towers_relabel T, paperTag_left]
      rw [h]
      exact (((MeasurePreserving.symm (paperTagEquiv (X := X)) hp).comp K.mf).comp hp).comp hQ
    filter_upwards [e₁.quasiMeasurePreserving.ae hQE] with y hy
    change Q (E (V (Q y))) = V (Q y) at hy
    change Q (S y) = V (Q y)
    rwa [formula]
  exact transport_components_aux μ (equivAsAuto T) (equivAsAuto T.symm) hT hI S
    (K.transported e q he hq heq hqe).mf.measurable E Q hE hQ hEQ hQE com comQ

end A21Weak
