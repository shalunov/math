import FirstJump.Estimates.Selector

/-! Erase the blank restriction, then integrate the matching prefix against
the second coordinate of the dominating product law. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

def Sat (k : ℕ) : Set Ω := {a | bits k a.1.2 = bits k a.2}
def erase (a : Ω) : Pair := (a.1.1, a.2)

theorem measurable_erase : Measurable erase :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

theorem measurable_sat (k : ℕ) : MeasurableSet (Sat k) :=
  measurableSet_eq_fun ((bits_measurable k).comp (measurable_snd.comp measurable_fst))
    ((bits_measurable k).comp measurable_snd)

def PrefixMass : Prop :=
  ∀ k (a : Fin k → Bool), μ {r | bits k r = a} = ((2 : ℝ≥0∞)^k)⁻¹

theorem cancel_prefix (mass : PrefixMass) (k : ℕ) :
    ((ν.prod μ).restrict (Sat k)).map erase = ((2 : ℝ≥0∞)^k)⁻¹ • ν := by
  apply Measure.ext_prod
  intro s t hs ht
  let D := {p : Pair | p.2 ∈ t ∧ bits k p.1 = bits k p.2}
  have hd : MeasurableSet D := (ht.preimage measurable_snd).inter
    (measurableSet_eq_fun ((bits_measurable k).comp measurable_fst)
      ((bits_measurable k).comp measurable_snd))
  have md : ν D = ((2 : ℝ≥0∞)^k)⁻¹ * μ t := by
    rw [Measure.prod_apply_symm hd, ← lintegral_indicator_const ht]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ t
    · rw [indicator_of_mem hu]
      simpa [D, hu] using mass k (bits k u)
    · simp [D, hu]
  rw [Measure.map_apply measurable_erase (hs.prod ht), Measure.restrict_apply
    ((hs.prod ht).preimage measurable_erase)]
  have eq : erase ⁻¹' (s ×ˢ t) ∩ Sat k =
      MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ D) := by
    ext ⟨⟨m,h⟩,u⟩
    change ((m ∈ s ∧ u ∈ t) ∧ bits k h = bits k u) ↔ _
    exact and_assoc
  rw [eq, (measurePreserving_prodAssoc μ μ μ).measure_preimage
    (hs.prod hd).nullMeasurableSet, Measure.prod_prod, md, Measure.smul_apply,
    smul_eq_mul, Measure.prod_prod, mul_left_comm]

theorem Selector.joint (mass : PrefixMass) {q : Selector} {T : Tape → Tape → Tape}
    {w z : Tape} {A : ℝ≥0∞} (hw : Measurable fun r => T r w)
    (hz : Measurable fun r => T r z) (hm : q.Matches T z)
    (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν) :
    q.law.map (lift fun r => T r w) ≤ A • ν := by
  let f : Pair → Ω := Prod.map (fun r => (T r w, T r z)) id
  have mf : Measurable f := (hw.prodMk hz).prodMap measurable_id
  have ds : q.event ≤ᵐ[ν] f ⁻¹' Sat q.k := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae hm] with a ha
    change q.read a.1 = some (bits q.k a.2) → bits q.k (T a.1 z) = bits q.k a.2
    rcases ha with h|h <;> simp [h]
  have sub : (ν.restrict q.event).map f ≤ A • (ν.prod μ).restrict (Sat q.k) := by
    refine (Measure.map_mono (Measure.restrict_mono' ds le_rfl) mf).trans ?_
    rw [← Measure.restrict_map mf (measurable_sat _), ← Measure.restrict_smul]
    exact Measure.restrict_mono_measure (map_pair_le (hw.prodMk hz) hj) _
  have bound := Measure.map_mono sub measurable_erase
  rw [Measure.map_map measurable_erase mf,
    Measure.map_smul _ measurable_erase.aemeasurable, cancel_prefix mass] at bound
  rw [q.law_eq, Measure.map_smul _ (lift_measurable hw).aemeasurable]
  have he : (2 : ℝ≥0∞)^q.k • A • ((2 : ℝ≥0∞)^q.k)⁻¹ • ν = A • ν := by
    rw [smul_comm _ A, ← mul_smul ((2 : ℝ≥0∞)^q.k) _ ν, ENNReal.mul_inv_cancel (by positivity) (by finiteness),
      one_smul]
  refine le_trans ?_ he.le
  intro s
  exact mul_le_mul_right (bound s) _

/-- Prefix length and table size disappear from the bound, for every
integrable input including signed state averages. -/
theorem Selector.average (mass : PrefixMass) {q : Selector} {T : Tape → Tape → Tape}
    {w z : Tape} {A : ℝ≥0∞} (hA : A ≠ ∞) (hw : Measurable fun r => T r w)
    (hz : Measurable fun r => T r z) (hm : q.Matches T z)
    (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν)
    {g : Pair → ℝ} (hg : Integrable g ν) :
    (∫ p, |g (T p.1 w, p.2)| ∂q.law) ≤ A.toReal * ∫ y, |g y| ∂ν :=
  density_integral hA (lift_measurable hw) (joint mass hw hz hm hj) hg.abs
    (fun _ => abs_nonneg _)

end FirstJump.Estimates
