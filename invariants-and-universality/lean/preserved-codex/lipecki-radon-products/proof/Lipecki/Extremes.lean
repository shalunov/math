import Lipecki.Radon
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology CompactlySupported Classical
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
noncomputable section
namespace InvariantsUniversality.MeasureGeometry.Lipecki
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

attribute [local instance] scaled_finite

omit [CompactSpace X] in
theorem regular_cond (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] {s : Set X}
    (h : μ s ≠ 0) : (cond μ s).Regular := by
  have : (μ.restrict s).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ s)
  exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr h)

theorem no_split {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    (h : represent μ ∈ (radon X).extremePoints ℝ)
    {s : Set X} (hs : MeasurableSet s) (hp : μ s ≠ 0) (hq : μ sᶜ ≠ 0) : False := by
  have p := cond_isProbabilityMeasure hp
  have q := cond_isProbabilityMeasure hq
  have rp := regular_cond μ hp
  have rq := regular_cond μ hq
  have ha : 0 < μ.real s := ENNReal.toReal_pos hp (measure_ne_top μ s)
  have hb : 0 < μ.real sᶜ := ENNReal.toReal_pos hq (measure_ne_top μ sᶜ)
  have mix : ENNReal.ofReal (μ.real s) • cond μ s +
      ENNReal.ofReal (μ.real sᶜ) • cond μ sᶜ = μ := by
    ext t _
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [mul_comm, mul_comm (μ sᶜ)]
    exact cond_add_cond_compl_eq hs μ
  have coeff : μ.real s + μ.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs, probReal_univ]
  have eq : represent (cond μ s) = represent μ := by
    apply (mem_extremePoints_iff_left.mp h).2 _ ⟨_,p,rp,rfl⟩ _ ⟨_,q,rq,rfl⟩
    refine ⟨_,_,ha,hb,coeff,?_⟩
    rw [← represent_smul _ _ ha.le, ← represent_smul _ _ hb.le, ← represent_add]
    have congr_repr (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β]
        (he : α = β) : represent α = represent β := by subst β; rfl
    exact congr_repr _ _ mix
  have hh := DFunLike.congr_fun (faithful eq) sᶜ
  rw [cond_apply hs, inter_compl_self, measure_empty, mul_zero] at hh
  exact hq hh.symm

/-- On arbitrary compact Hausdorff spaces the regularity hypothesis gives
a conull support, even when a countable base is unavailable. -/
theorem extreme_iff (L : Ambient X) :
    L ∈ (radon X).extremePoints ℝ ↔ ∃ x : X, point x = L := by
  refine ⟨fun h => ?_,by rintro ⟨x,rfl⟩; exact point_extreme x⟩
  obtain ⟨μ,hμ,rμ,rfl⟩ := (mem_extremePoints.mp h).1
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae_of_regular
  obtain ⟨x,hx⟩ := hs.exists
  refine ⟨x,(represented_point ?_).symm⟩
  apply (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).1
  apply hs.mono
  intro y hy
  change y = x
  by_contra hne
  obtain ⟨u,v,hu,hv,hyu,hxv,hd⟩ := t2_separation hne
  have hp := (Measure.mem_support_iff_forall y).mp hy u (hu.mem_nhds hyu)
  have hq := (Measure.mem_support_iff_forall x).mp hx uᶜ
    (Filter.mem_of_superset (hv.mem_nhds hxv) (fun _ hz hu' => disjoint_left.mp hd hu' hz))
  exact no_split h hu.measurableSet hp.ne' hq.ne'

theorem extreme_exists [Nonempty X] : ((radon X).extremePoints ℝ).Nonempty :=
  ⟨_,point_extreme (Classical.arbitrary X)⟩

theorem radon_nontrivial [Nontrivial X] : Nontrivial (radon X) := by
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  exact ⟨⟨⟨_,point_mem x⟩,⟨_,point_mem y⟩,fun e => h (point_inj (congrArg Subtype.val e))⟩⟩

theorem radon_subsingleton [Subsingleton X] [Nonempty X] : Subsingleton (radon X) := by
  let x := Classical.arbitrary X
  have all_eq (L : radon X) : L.val = point x := by
    obtain ⟨μ,hμ,_,he⟩ := L.property
    rw [← he]
    apply represented_point
    have hx : {x} = (univ : Set X) := Set.eq_univ_of_forall (fun y => Subsingleton.elim y x)
    rw [hx,measure_univ]
  exact ⟨fun L M => Subtype.ext ((all_eq L).trans (all_eq M).symm)⟩

theorem point_pairs {x y u v : X} (he : point x + point y = point u + point v) :
    (point x = point u ∧ point y = point v) ∨
    (point x = point v ∧ point y = point u) := by
  by_cases h : x = u
  · subst u
    exact .inl ⟨rfl,add_left_cancel he⟩
  by_cases k : x = v
  · subst v
    exact .inr ⟨rfl,add_left_cancel (he.trans (add_comm _ _))⟩
  have := regular_dirac x
  have := regular_dirac y
  have := regular_dirac u
  have := regular_dirac v
  have eq : Measure.dirac x + Measure.dirac y = Measure.dirac u + Measure.dirac v := by
    apply faithful
    rw [represent_add,represent_add]
    exact he
  have hx := DFunLike.congr_fun eq {x}
  simp [Ne.symm h,Ne.symm k] at hx

theorem domination [Nontrivial X] (z : X) {L : Ambient X} (h : L ∈ radon X)
    (hd : ∀ d ∈ (radon X).extremePoints ℝ, L + d - point z ∈ radon X) :
    L = point z := by
  obtain ⟨ρ,hρ,rρ,rfl⟩ := h
  obtain ⟨y,hy⟩ := exists_ne z
  obtain ⟨ν,hν,rν,he⟩ := hd _ (point_extreme y)
  have := regular_dirac z
  have := regular_dirac y
  have eq : ν + Measure.dirac z = ρ + Measure.dirac y := by
    apply faithful
    rw [represent_add,represent_add]
    exact eq_sub_iff_add_eq.mp he
  have hx := DFunLike.congr_fun eq {z}
  simp [hy] at hx
  exact represented_point (le_antisymm prob_le_one (hx ▸ le_add_self))

theorem radon_conditions [Nontrivial X] : ExtremePairConditions (radon X) where
  unique_midpair := by
    intro a ha b hb _ c hc d hd h
    obtain ⟨x,rfl⟩ := (extreme_iff _).mp ha
    obtain ⟨y,rfl⟩ := (extreme_iff _).mp hb
    obtain ⟨u,rfl⟩ := (extreme_iff _).mp hc
    obtain ⟨v,rfl⟩ := (extreme_iff _).mp hd
    exact point_pairs h
  domination := by
    intro e he
    obtain ⟨x,rfl⟩ := (extreme_iff _).mp he
    exact fun _ => domination x

end InvariantsUniversality.MeasureGeometry.Lipecki
