import IUAppendixA21TowerMeasure

/-! The measured swap/conjugacy calculation on the actual half-and-half law.
The arbitrary root is a measure-preserving map satisfying its square a.e. -/

open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace IUAppendixA21MeasureSwap
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

private theorem leftEmb : MeasurableEmbedding (@Sum.inl X Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩
private theorem rightEmb : MeasurableEmbedding (@Sum.inr X Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

private theorem mix_mass (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    disjointLaw μ ν univ = 1 := by
  simp only [disjointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    leftEmb.map_apply, rightEmb.map_apply, preimage_univ, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

private theorem mix_left_eq {μ μ' : Measure X} {ν ν' : Measure Y}
    (h : disjointLaw μ ν = disjointLaw μ' ν') : μ = μ' := by
  ext s _
  have he := congrArg (fun m : Measure (Sum X Y) => m (Sum.inl '' s)) h
  simp only [disjointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    leftEmb.map_apply, rightEmb.map_apply, preimage_image_eq _ Sum.inl_injective,
    preimage_inr_image_inl, measure_empty, mul_zero, add_zero] at he
  exact (ENNReal.mul_right_inj (by simp) (by simp)).mp he

private theorem mix_right_eq {μ μ' : Measure X} {ν ν' : Measure Y}
    (h : disjointLaw μ ν = disjointLaw μ' ν') : ν = ν' := by
  ext s _
  have he := congrArg (fun m : Measure (Sum X Y) => m (Sum.inr '' s)) h
  simp only [disjointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    leftEmb.map_apply, rightEmb.map_apply, preimage_image_eq _ Sum.inr_injective,
    preimage_inl_image_inr, measure_empty, mul_zero, zero_add] at he
  exact (ENNReal.mul_right_inj (by simp) (by simp)).mp he

private theorem map_stays (S : Sum X Y → Sum X Y) (f : X → X) (g : Y → Y)
    (μ : Measure X) (ν : Measure Y) (hm : Measurable S) (hf : Measurable f) (hg : Measurable g)
    (fl : ∀ᵐ x ∂μ, S (.inl x) = .inl (f x)) (gr : ∀ᵐ y ∂ν, S (.inr y) = .inr (g y)) :
    (disjointLaw μ ν).map S = disjointLaw (μ.map f) (ν.map g) := by
  unfold disjointLaw
  rw [Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_inl,
    Measure.map_map hm measurable_inr, Measure.map_map measurable_inl hf,
    Measure.map_map measurable_inr hg]
  have fEq : (μ.map (S ∘ Sum.inl)) = μ.map (Sum.inl ∘ f) := Measure.map_congr fl
  have gEq : (ν.map (S ∘ Sum.inr)) = ν.map (Sum.inr ∘ g) := Measure.map_congr gr
  rw [fEq, gEq]

private theorem map_swaps (S : Sum X Y → Sum X Y) (f : X → Y) (g : Y → X)
    (μ : Measure X) (ν : Measure Y) (hm : Measurable S) (hf : Measurable f) (hg : Measurable g)
    (fl : ∀ᵐ x ∂μ, S (.inl x) = .inr (f x)) (gr : ∀ᵐ y ∂ν, S (.inr y) = .inl (g y)) :
    (disjointLaw μ ν).map S = disjointLaw (ν.map g) (μ.map f) := by
  unfold disjointLaw
  rw [Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_inl,
    Measure.map_map hm measurable_inr, Measure.map_map measurable_inl hg,
    Measure.map_map measurable_inr hf]
  have fEq : (μ.map (S ∘ Sum.inl)) = μ.map (Sum.inr ∘ f) := Measure.map_congr fl
  have gEq : (ν.map (S ∘ Sum.inr)) = ν.map (Sum.inl ∘ g) := Measure.map_congr gr
  rw [fEq, gEq]
  exact add_comm _ _

private theorem probability_nonempty (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  classical
  by_contra h
  have he : (Set.univ : Set X) = ∅ := by ext x; exact (h ⟨x⟩).elim
  have h0 : μ univ = 0 := by rw [he, measure_empty]
  rw [measure_univ] at h0
  exact one_ne_zero h0

private noncomputable def projL (μ : Measure X) [IsProbabilityMeasure μ] : Sum X Y → X :=
  Sum.elim id (fun _ => Classical.choice (probability_nonempty μ))
private noncomputable def projR (ν : Measure Y) [IsProbabilityMeasure ν] : Sum X Y → Y :=
  Sum.elim (fun _ => Classical.choice (probability_nonempty ν)) id

private theorem meas_projL (μ : Measure X) [IsProbabilityMeasure μ] :
    Measurable (projL (Y := Y) μ) := measurable_id.sumElim measurable_const
private theorem meas_projR (ν : Measure Y) [IsProbabilityMeasure ν] :
    Measurable (projR (X := X) ν) := measurable_const.sumElim measurable_id

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem disjoint_left_sector (T : Auto X X) (U : Auto Y Y) :
    (disjoint T U) ⁻¹' leftSector = leftSector := by
  ext z
  cases z with
  | inl x => change Sum.inl (T x) ∈ leftSector ↔ Sum.inl x ∈ leftSector; simp [leftSector]
  | inr y => change Sum.inr (U y) ∈ leftSector ↔ Sum.inr y ∈ leftSector; simp [leftSector]

private theorem ae_root_commutes {M : Measure (Sum X Y)} {S R : Sum X Y → Sum X Y}
    (hS : MeasurePreserving S M M) (sq : (fun z => S (S z)) =ᵐ[M] R) :
    S ∘ R =ᵐ[M] R ∘ S :=
  (sq.fun_comp S).symm.trans (hS.quasiMeasurePreserving.ae_eq_comp sq)

theorem root_stays_or_swaps (T : Auto X X) (U : Auto Y Y) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ) (hU : Ergodic U ν) (S : Sum X Y → Sum X Y)
    (hS : MeasurePreserving S (disjointLaw μ ν) (disjointLaw μ ν))
    (sq : (fun z => S (S z)) =ᵐ[disjointLaw μ ν] disjoint T U) :
    S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] leftSector ∨
      S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] rightSector := by
  have hL : MeasurableSet (leftSector : Set (Sum X Y)) := leftEmb.measurableSet_range
  have inv : (disjoint T U) ⁻¹' (S ⁻¹' leftSector) =ᵐ[disjointLaw μ ν] S ⁻¹' leftSector := by
    calc
      _ = (S ∘ disjoint T U) ⁻¹' leftSector := rfl
      _ =ᵐ[disjointLaw μ ν] ((disjoint T U).toFun ∘ S) ⁻¹' leftSector :=
        (ae_root_commutes hS sq).preimage leftSector
      _ = S ⁻¹' leftSector := by
        rw [preimage_comp, disjoint_left_sector]
  have hm : disjointLaw μ ν (S ⁻¹' leftSector) = (2 : ℝ≥0∞)⁻¹ :=
    (hS.measure_preimage hL.nullMeasurableSet).trans (disjointLaw_two_half_sectors μ ν).1
  rcases disjoint_invariant_events T U μ ν hT hU (hL.preimage hS.measurable) inv with h | h | h | h
  · exact False.elim ((by simp : ((2 : ℝ≥0∞)⁻¹) ≠ 0)
      (hm.symm.trans ((measure_congr h).trans measure_empty)))
  · exact False.elim (ENNReal.one_half_lt_one.ne
      (hm.symm.trans ((measure_congr h).trans (mix_mass μ ν))))
  · exact Or.inl h
  · exact Or.inr h

private theorem stays_lifts (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Sum X Y → Sum X Y)
    (h : S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] leftSector) :
    (∀ᵐ x ∂μ, S (.inl x) = .inl (projL μ (S (.inl x)))) ∧
    (∀ᵐ y ∂ν, S (.inr y) = .inr (projR ν (S (.inr y)))) := by
  obtain ⟨a,b⟩ := (ae_disjointLaw_iff μ ν).mp h
  constructor
  · filter_upwards [a] with x hx
    change (S (.inl x) ∈ leftSector) = (Sum.inl x ∈ leftSector) at hx
    cases e : S (.inl x) with
    | inl z => rfl
    | inr z => simp [e, leftSector] at hx
  · filter_upwards [b] with y hy
    change (S (.inr y) ∈ leftSector) = (Sum.inr y ∈ leftSector) at hy
    cases e : S (.inr y) with
    | inl z => simp [e, leftSector] at hy
    | inr z => rfl

private theorem swaps_lifts (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Sum X Y → Sum X Y)
    (h : S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] rightSector) :
    (∀ᵐ x ∂μ, S (.inl x) = .inr (projR ν (S (.inl x)))) ∧
    (∀ᵐ y ∂ν, S (.inr y) = .inl (projL μ (S (.inr y)))) := by
  obtain ⟨a,b⟩ := (ae_disjointLaw_iff μ ν).mp h
  constructor
  · filter_upwards [a] with x hx
    change (S (.inl x) ∈ leftSector) = (Sum.inl x ∈ rightSector) at hx
    cases e : S (.inl x) with
    | inl z => simp [e, leftSector, rightSector] at hx
    | inr z => rfl
  · filter_upwards [b] with y hy
    change (S (.inr y) ∈ leftSector) = (Sum.inr y ∈ rightSector) at hy
    cases e : S (.inr y) with
    | inl z => rfl
    | inr z => simp [e, leftSector, rightSector] at hy

/-- Fixed components would give a measure-preserving square root of each restriction. -/
theorem root_stays_gives_first_square (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Sum X Y → Sum X Y) (hS : MeasurePreserving S (disjointLaw μ ν) (disjointLaw μ ν))
    (sq : (fun z => S (S z)) =ᵐ[disjointLaw μ ν] disjoint T U)
    (h : S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] leftSector) :
    ∃ f : X → X, MeasurePreserving f μ μ ∧ (fun x => f (f x)) =ᵐ[μ] T := by
  let f := projL μ ∘ S ∘ Sum.inl
  let g := projR ν ∘ S ∘ Sum.inr
  have hf : Measurable f := (meas_projL μ).comp (hS.measurable.comp measurable_inl)
  have hg : Measurable g := (meas_projR ν).comp (hS.measurable.comp measurable_inr)
  obtain ⟨a,b⟩ := stays_lifts μ ν S h
  have e := (map_stays S f g μ ν hS.measurable hf hg a b).symm.trans hS.map_eq
  have p : MeasurePreserving f μ μ := ⟨hf,mix_left_eq e⟩
  refine ⟨f,p,?_⟩
  have a₁ := p.quasiMeasurePreserving.ae a
  have q := ((ae_disjointLaw_iff μ ν).mp sq).1
  filter_upwards [a,a₁,q] with x ax ax' qx
  apply Sum.inl.inj
  calc
    Sum.inl (f (f x)) = S (.inl (f x)) := ax'.symm
    _ = S (S (.inl x)) := congrArg S ax.symm
    _ = Sum.inl (T x) := qx

/-- Both actual cross restrictions, with the measured square read back on both. -/
theorem root_swaps_gives_cross_maps (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Sum X Y → Sum X Y) (hS : MeasurePreserving S (disjointLaw μ ν) (disjointLaw μ ν))
    (sq : (fun z => S (S z)) =ᵐ[disjointLaw μ ν] disjoint T U)
    (h : S ⁻¹' leftSector =ᵐ[disjointLaw μ ν] rightSector) :
    ∃ f : X → Y, ∃ g : Y → X, MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
      (g ∘ f) =ᵐ[μ] T ∧ (f ∘ g) =ᵐ[ν] U ∧
      (∀ᵐ x ∂μ, S (.inl x) = .inr (f x)) ∧ (∀ᵐ y ∂ν, S (.inr y) = .inl (g y)) := by
  let f := projR ν ∘ S ∘ Sum.inl
  let g := projL μ ∘ S ∘ Sum.inr
  have hf : Measurable f := (meas_projR ν).comp (hS.measurable.comp measurable_inl)
  have hg : Measurable g := (meas_projL μ).comp (hS.measurable.comp measurable_inr)
  obtain ⟨a,b⟩ := swaps_lifts μ ν S h
  have e := (map_swaps S f g μ ν hS.measurable hf hg a b).symm.trans hS.map_eq
  have pf : MeasurePreserving f μ ν := ⟨hf,mix_right_eq e⟩
  have pg : MeasurePreserving g ν μ := ⟨hg,mix_left_eq e⟩
  obtain ⟨ql,qr⟩ := (ae_disjointLaw_iff μ ν).mp sq
  refine ⟨f,g,pf,pg,?_,?_,a,b⟩
  · have b₁ := pf.quasiMeasurePreserving.ae b
    filter_upwards [a,b₁,ql] with x ax (bx : S (.inr (f x)) = .inl (g (f x))) qx
    apply Sum.inl.inj
    calc
      Sum.inl (g (f x)) = S (.inr (f x)) := bx.symm
      _ = S (S (.inl x)) := congrArg S ax.symm
      _ = Sum.inl (T x) := qx
  · have a₁ := pg.quasiMeasurePreserving.ae a
    filter_upwards [b,a₁,qr] with y byy (ay : S (.inl (g y)) = .inr (f (g y))) qy
    apply Sum.inr.inj
    calc
      Sum.inr (f (g y)) = S (.inl (g y)) := ay.symm
      _ = S (S (.inr y)) := congrArg S byy.symm
      _ = Sum.inr (U y) := qy

/-- A measure conjugacy, including both actual MP maps and both a.e. inverse laws. -/
def AEConjugate (T : Auto X X) (U : Auto Y Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ f : X → Y, ∃ g : Y → X, MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
    (g ∘ f) =ᵐ[μ] id ∧ (f ∘ g) =ᵐ[ν] id ∧ (f ∘ T.toFun) =ᵐ[μ] U.toFun ∘ f

theorem ae_conjugate_of_cross_square (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) (hTi : MeasurePreserving T.invFun μ μ)
    (f : X → Y) (g : Y → X) (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (sf : (g ∘ f) =ᵐ[μ] T) (sg : (f ∘ g) =ᵐ[ν] U) :
    AEConjugate T U μ ν := by
  let r := T.invFun ∘ g
  have hr : MeasurePreserving r ν μ := hTi.comp hg
  have com : (f ∘ T.toFun) =ᵐ[μ] U.toFun ∘ f :=
    (sf.fun_comp f).symm.trans (hf.quasiMeasurePreserving.ae_eq_comp sg)
  refine ⟨f,r,hf,hr,?_,?_,com⟩
  · filter_upwards [sf] with x h
    show T.invFun (g (f x)) = x
    exact (congrArg T.invFun h).trans (T.left_inv x)
  · have c := hr.quasiMeasurePreserving.ae_eq_comp com
    filter_upwards [c,sg] with y h h'
    have e : f (T (r y)) = U (f (r y)) := h
    change f (g y) = U y at h'
    have e' : U (f (r y)) = U y := by
      rw [← e]
      change f (T (T.invFun (g y))) = U y
      rw [T.right_inv]
      exact h'
    exact (U.left_inv _).symm.trans ((congrArg U.invFun e').trans (U.left_inv _))

theorem disjoint_ae_square_of_conjugacy (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) (hT : MeasurePreserving T μ μ)
    (h : AEConjugate T U μ ν) :
    ∃ S : Sum X Y → Sum X Y, MeasurePreserving S (disjointLaw μ ν) (disjointLaw μ ν) ∧
      (fun z => S (S z)) =ᵐ[disjointLaw μ ν] disjoint T U := by
  obtain ⟨f,g,hf,hg,gl,gr,com⟩ := h
  let S : Sum X Y → Sum X Y := Sum.elim (Sum.inr ∘ f) (Sum.inl ∘ T.toFun ∘ g)
  have hS : Measurable S := (measurable_inr.comp hf.measurable).sumElim
    (measurable_inl.comp (hT.measurable.comp hg.measurable))
  have ht := hT.comp hg
  have pm : MeasurePreserving S (disjointLaw μ ν) (disjointLaw μ ν) := by
    refine ⟨hS,?_⟩
    rw [map_swaps S f (T.toFun ∘ g) μ ν hS hf.measurable ht.measurable
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl),
      hf.map_eq, ht.map_eq]
  refine ⟨S,pm,(ae_disjointLaw_iff μ ν).mpr ⟨?_,?_⟩⟩
  · filter_upwards [gl] with x hx
    exact congrArg (fun w => Sum.inl (T w)) hx
  · have w := hg.quasiMeasurePreserving.ae_eq_comp com
    filter_upwards [w,gr] with y hy gy
    exact congrArg Sum.inr (hy.trans (congrArg U.toFun gy))


theorem tower_inverse_preserving (T : Auto X X) (μ : Measure X)
    (hT : MeasurePreserving T μ μ) (hTi : Measurable T.invFun) :
    MeasurePreserving (tower T).invFun (towerLaw μ) (towerLaw μ) := by
  let C : (X × Bool) ≃ᵐ (X × Bool) :=
    { toEquiv :=
        { toFun := (tower T).toFun
          invFun := (tower T).invFun
          left_inv := (tower T).left_inv
          right_inv := (tower T).right_inv }
      measurable_toFun := tower_measurable T hT.measurable
      measurable_invFun := by
        change Measurable (fun z : X × Bool =>
          if z.2 then (z.1,false) else (T.invFun z.1,true))
        have h : MeasurableSet {z : X × Bool | z.2 = true} :=
          measurable_snd (measurableSet_singleton true)
        exact Measurable.ite h (measurable_fst.prodMk measurable_const)
          ((hTi.comp measurable_fst).prodMk measurable_const) }
  exact MeasurePreserving.symm C (tower_preserving T μ hT)

/-- Applied to the two actual towers, ergodicity and rootlessness force the
swap, so there is no sector-flipping premise in the printed receiver. -/
theorem doubled_tower_ae_square_iff_tower_conjugate
    (T : Auto X X) (U : Auto Y Y) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ) (hU : Ergodic U ν)
    (hTi : Measurable T.invFun) :
    (∃ S : Sum (X × Bool) (Y × Bool) → Sum (X × Bool) (Y × Bool),
      MeasurePreserving S (disjointLaw (towerLaw μ) (towerLaw ν))
        (disjointLaw (towerLaw μ) (towerLaw ν)) ∧
      (fun z => S (S z)) =ᵐ[disjointLaw (towerLaw μ) (towerLaw ν)]
        disjoint (tower T) (tower U)) ↔
      AEConjugate (tower T) (tower U) (towerLaw μ) (towerLaw ν) := by
  let P := towerLaw μ
  let Q := towerLaw ν
  let R := tower T
  let V := tower U
  have hR : Ergodic R P := tower_ergodic T μ hT
  have hV : Ergodic V Q := tower_ergodic U ν hU
  constructor
  · rintro ⟨S,hS,sq⟩
    rcases root_stays_or_swaps R V P Q hR hV S hS sq with st | sw
    · exact False.elim (tower_no_measure_preserving_ae_square T μ hT
        (root_stays_gives_first_square R V P Q S hS sq st))
    · obtain ⟨f,g,hf,hg,l,r,_⟩ := root_swaps_gives_cross_maps R V P Q S hS sq sw
      exact ae_conjugate_of_cross_square R V P Q
        (tower_inverse_preserving T μ hT.toMeasurePreserving hTi) f g hf hg l r
  · exact disjoint_ae_square_of_conjugacy R V P Q hR.toMeasurePreserving

end IUAppendixA21MeasureSwap
