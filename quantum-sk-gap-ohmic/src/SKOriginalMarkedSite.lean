module
public import SKOriginalSiteProduct
public import SKRingInsertion
public import SKWickRatio
public import SKOriginalWick

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Finset Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {n : ℕ} {Γ β : ℝ}

def joinRails (x : Fin n→Rail 1) : Rail n := fun t i=>x i t 0

theorem joinRails_meas (n : ℕ) : Measurable (joinRails (n:=n)) :=
  Measurable.of_eval fun t=>Measurable.of_eval fun i=>
    (measurable_pi_apply (0:Fin 1)).comp ((measurable_pi_apply t).comp (measurable_pi_apply i))

theorem join_site (x : Rail n) : joinRails (siteRails x) = x := rfl

theorem unroll_site (x : Rail n) (i : Fin n) (t : ℝ) :
    unrollRail (siteRails x i) t 0 = unrollRail x t i := rfl

private theorem tile_meas (x : Rail n) : Measurable (tile x) :=
  (measurable_of_finite (fun z : Cube n×Cube n=>overlap z.1 z.2)).comp
    (((unrollRail_m x).comp measurable_fst).prodMk ((unrollRail_m x).comp measurable_snd))

private theorem tile_mem (x : Rail n) : MemLp (tile x) 2 clock2 :=
  MemLp.of_bound (tile_meas x).aestronglyMeasurable 1
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      by_cases hn : 0<n
      · exact overlap_le hn _ _
      obtain rfl : n=0 := by omega
      simp [tile,overlap])

private theorem site_tile (hn : 0<n) (x : Rail n) (y : ℝ×ℝ) :
    (n:ℝ)*tile x y=∑ i,tile (siteRails x i) y := by
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [tile,overlap,Fin.sum_univ_one,Nat.cast_one,div_one]
  field_simp
  rfl

theorem railMark_site_sum (hn : 0<n) (K : Kern) (x : Rail n) :
    railMark K x = many (railMark K) (siteRails x) := by
  unfold railMark many
  simp only [Nat.cast_one,one_mul]
  have hi (i : Fin n) : Integrable (fun y=>K y*tile (siteRails x i) y) clock2 :=
    (Lp.memLp K).integrable_mul (tile_mem _)
  rw [← integral_const_mul,← integral_finsetSum _ (fun i _=>hi i)]
  apply integral_congr_ae
  filter_upwards with y
  calc
    (n:ℝ)*(K y * tile x y) = K y*((n:ℝ)*tile x y) := by ring
    _ = _ := by rw [site_tile hn,Finset.mul_sum]

theorem rail_mark_tame (K : Kern) (n : ℕ) : Tame (railMark (n:=n) K) := by
  refine ⟨railMark_m _ _,(n:ℝ)*(∫ y,|K y| ∂clock2),fun x=>?_⟩
  unfold railMark
  rw [abs_mul,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (abs_integral_le_integral_abs ..).trans (integral_mono
    ((Lp.memLp K).integrable_mul (tile_mem x)).abs ((Lp.memLp K).integrable (by norm_num)).abs ?_)
  intro y
  change |K y * tile x y| ≤ |K y|
  rw [abs_mul]
  have h : |tile x y|≤1 := by
    by_cases hn : 0<n
    · exact overlap_le hn _ _
    obtain rfl : n=0 := by omega
    simp [tile,overlap]
  exact mul_le_of_le_one_right (abs_nonneg _) h

def freeSite (Γ β : ℝ) : Measure (Rail 1) := (freeLoops 1 Γ β).map (rail β)
def markedSite (Γ β : ℝ) (K : Kern) : Measure (Rail 1) :=
  reweight (freeSite Γ β) (railMark K)

theorem freeSite_prob (hg : 0≤Γ) (hb : 0<β) : IsProbabilityMeasure (freeSite Γ β) := by
  have := free_prob hg hb 1
  exact ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)

theorem markedSite_prob (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    IsProbabilityMeasure (markedSite Γ β K) := by
  have := freeSite_prob hg hb
  exact reweight_prob _ (rail_mark_tame _ _)

theorem free_site_normalizer (hb : 0≤β) (K : Kern) :
    expoZ (freeSite Γ β) (railMark K) = expoZ (freeLoops 1 Γ β) (localMark β K) := by
  unfold freeSite expoZ
  rw [integral_map (rail_m β).aemeasurable (railMark_m K 1).exp.aestronglyMeasurable]
  simp_rw [railMark_eq hb]
  rfl

/-- No alternate one-site clock law: this is the pushforward of
the exact original corrected one-spin ring law. -/
theorem marked_site_is_ring (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    markedSite Γ β K = (ringLaw Γ β K).map (rail β) := by
  have := free_prob hg hb 1
  have := ring_prob hg hb K
  have := freeSite_prob hg hb
  have := markedSite_prob hg hb K
  have : IsProbabilityMeasure ((ringLaw Γ β K).map (rail β)) :=
    ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)
  ext S hS
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (markedSite Γ β K).real S =
    (((ringLaw Γ β K).map (rail β)) S).toReal
  rw [Measure.map_apply (rail_m β) hS]
  change (reweight (freeSite Γ β) (railMark K)).real S = (ringLaw Γ β K).real ((rail β)⁻¹' S)
  rw [reweight_real (rail_mark_tame K 1) hS,ringLaw,
    reweight_real (local_tilt_tame β K 1) ((rail_m β) hS),free_site_normalizer hb.le]
  congr 1
  rw [freeSite,Measure.restrict_map (rail_m β) hS,
    integral_map (rail_m β).aemeasurable (railMark_m K 1).exp.aestronglyMeasurable]
  simp_rw [railMark_eq hb.le]
  rfl

theorem original_site_field_tame (β : ℝ) (e : Bond n) :
    Tame (fun x=>rails β (joinRails x) e) := by
  refine ⟨(rails_m β e).comp (joinRails_meas n),|β/Real.sqrt (2*n)|,fun x=>?_⟩
  exact bounded_coeff β (unrollRail_m _) e

private theorem wick_reweight {P J : Type} [MeasurableSpace P] [Fintype J]
    {μ : Measure P} [IsProbabilityMeasure μ] {b : P→ℝ} (h : Tame b)
    {F : J→P→ℝ} (hF : ∀ j,Tame (F j)) :
    wickValue μ b F = Real.log (expoZ μ b) + wickValue (reweight μ b) (fun _=>0) F := by
  have := reweight_prob μ h
  unfold wickValue gValue
  have e (g : J→ℝ) : gLog μ b F 1 (renorm 1) g =
      Real.log (expoZ μ b) + gLog (reweight μ b) (fun _=>0) F 1 (renorm 1) g := by
    unfold gLog
    have ef (z : P) : gScore b F 1 (renorm 1) g z = b z + gScore (fun _=>0) F 1 (renorm 1) g z := by
      simp only [gScore,zero_add]
    rw [show gScore b F 1 (renorm 1) g =
      (fun z=>b z+gScore (fun _=>0) F 1 (renorm 1) g z) from funext ef]
    exact relative_expo h (score_tame (tame_const 0) hF 1 (renorm 1) g)
  simp_rw [e]
  rw [integral_add (integrable_const _) (g_log_int (tame_const 0) hF _ _),
    integral_const,probReal_univ,one_smul]

/-- Exact original corrected finite pressure, split into the one-spin
free log partition and a Wick term on true independent marked rings.
The Wick term keeps the full, unprojected original bonds. -/
theorem corrected_total_on_marked_sites (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern) :
    totalW Γ β K n = (n:ℝ)*ringFree Γ β K +
      wickValue (iidPaths (markedSite Γ β K) n) (fun _=>0) (fun e x=>rails β (joinRails x) e) := by
  have := freeSite_prob hg hb
  have := free_prob hg hb n
  let F (e : Bond n) (x : Fin n→Rail 1) := rails β (joinRails x) e
  let b := railMark (n:=1) K
  have ht := rail_mark_tame K 1
  have hF : ∀ e,Tame (F e) := original_site_field_tame β
  have hh : wickValue ((freeLoops n Γ β).map (rail β)) (railMark K) (fun e x=>rails β x e) =
      wickValue (iidPaths (freeSite Γ β) n) (many b) F := by
    rw [freeSite,← free_site_product hg hb n]
    change _ = wickValue ((freeLoops n Γ β).map (siteHistory β n)) (many b) F
    rw [siteHistory,← Measure.map_map (siteRails_meas n) (rail_m β),
      wick_push _ _ (many_tame n ht).1 (fun e=>(hF e).1) (siteRails_meas n)]
    congr 1
    funext x
    exact railMark_site_sum hn K x
  rw [total_rail hn Γ hb K,hh,wick_reweight (many_tame n ht) hF,
    many_mass,← iid_tilt ht n,free_site_normalizer hb.le,Real.log_pow]
  rfl

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.railMark_site_sum
#print axioms SK.ProjectedOverlap.marked_site_is_ring
#print axioms SK.ProjectedOverlap.corrected_total_on_marked_sites
