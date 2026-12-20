module

public import SKR102Pass18SelectionJoin
public import SKCloneMarkedWindowLower

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology BigOperators Classical
namespace SK

/-- Literal existing positive oscillator reflection leaf, expressed in
the Pass17 import environment. The independent reflection proof's
legacy loader collides with the fused Pass17 declaration inventory. -/
def R102OriginalSummableOscillatorReflectionInput {β : ℝ} (Γ : ℝ) (hb : 0<β) : Prop :=
  ∀ (u w : ℕ→ℝ), (∀ i,0<u i) → (∀ i,0<w i) → Summable u →
    R102MarkedFiniteHalfReflection Γ β 0 (∑' i,u i • probeMark hb (w i))

/-- One chosen physical positive generic mark, in the actual finite
reflection and external-clock model. The auxiliary budget is smaller
than the requested one; the base strength u is never changed.
This external clock is not the optimizer's retained RayClock. -/
structure R102SmallPositiveGenericProbe {Γ β : ℝ} (hb : 0<β)
    (u w ε δ : ℝ) where
  L : Kern
  auxBudget : ℝ
  budget_pos : 0<auxBudget
  budget_le : auxBudget≤ε
  budget_small : u+auxBudget<δ
  aux : PositiveHarmonics hb ε L
  phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w + L)
  strength : ℕ→ℝ
  freq : ℕ→ℝ
  first_strength : strength 0=u
  first_freq : freq 0=w
  strength_pos : ∀ i,0<strength i
  freq_pos : ∀ i,0<freq i
  strength_sum : Summable strength
  strength_lt : (∑' i,strength i)<u+auxBudget
  literal_mark : HasSum (fun i=>strength i • probeMark hb (freq i)) (u • probeMark hb w+L)
  half_reflection : R102MarkedFiniteHalfReflection Γ β 0 (u • probeMark hb w+L)
  external : ℝ→ℝ
  external_clock : RayClock β external ((2/β^2) • (u • probeMark hb w+L))
    (2/β^2*(u+auxBudget))

/-- Use a smaller auxiliary tolerance at fixed u. The complete physical
bath is the exact original base oscillator followed by the auxiliary
positive generic oscillators. It is not an L² trial stationary mark. -/
theorem r102_small_positive_generic_probe
    (finite : R102OriginalAnchoredSpectralTraceInput)
    {Γ β u w ε δ : ℝ} (hg : 0<Γ) (hb : 0<β)
    (reflection : R102OriginalSummableOscillatorReflectionInput Γ hb) (hu : 0<u) (hw : 0<w)
    (he : 0<ε) (hd : u<δ) :
    Nonempty (R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) := by
  let a := min ε ((δ-u)/2)
  have ha : 0<a := lt_min he (by linarith)
  have small : u+a<δ := by
    have v := min_le_right ε ((δ-u)/2)
    change a≤(δ-u)/2 at v
    linarith
  have ale : a≤ε := min_le_left _ _
  obtain ⟨L,aux,phase⟩ := r102_anchored_fixed_positive_mark_phase finite hg hb hu hw ha
  obtain ⟨B,hB⟩ := ray_total_clock hb w hu.le aux
  obtain ⟨hL,ω,c,hp,hs,ht,hl⟩ := aux
  let U : ℕ→ℝ := Nat.rec u (fun i _=>c i)
  let W : ℕ→ℝ := Nat.rec w (fun i _=>ω i)
  have Upos (i : ℕ) : 0<U i := by
    cases i with
    | zero=>exact hu
    | succ j=>exact (hp j).2
  have Wpos (i : ℕ) : 0<W i := by
    cases i with
    | zero=>exact hw
    | succ j=>exact (hp j).1
  have hTail : HasSum (fun i : ℕ=>U (i+1)) (∑' i,c i) := hs.hasSum
  have hU : HasSum U (u+∑' i,c i) := hTail.zero_add
  have hMarkTail : HasSum (fun i : ℕ=>U (i+1) • probeMark hb (W (i+1))) L := hl
  have hMark : HasSum (fun i : ℕ=>U i • probeMark hb (W i)) (u • probeMark hb w+L) :=
    hMarkTail.zero_add
  have hRP := reflection U W Upos Wpos hU.summable
  rw [hMark.tsum_eq] at hRP
  refine ⟨⟨L,a,ha,ale,small,⟨hL.trans_le ale,ω,c,hp,hs,ht.trans_le ale,hl⟩,
    phase,U,W,rfl,rfl,Upos,Wpos,hU.summable,?_,hMark,hRP,B,hB⟩⟩
  rw [hU.tsum_eq]
  linarith only [ht]

/-- Exact canonical-row smallness on the external positive mark clock.
No slope estimate for the selected optimizer is proved here. -/
theorem r102_small_probe_external_mass
    {Γ β u w ε δ χ : ℝ} {hb : 0<β}
    (s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) (hχ : 0≤χ)
    (hδ : (χ*(β*(2/β^2))+1)*δ ≤ (1-χ)^2) (hu : 0<u) :
    χ*(∫ t in 0..β,s.external t)<(1-χ)^2 := by
  let q := χ*(β*(2/β^2))
  have hq : 0≤q := by unfold q; positivity
  have bound := mul_le_mul_of_nonneg_left (ray_mass_cap hb s.external_clock) hχ
  have eq : χ*(β*(2/β^2*(u+s.auxBudget)))=q*(u+s.auxBudget) := by unfold q; ring
  rw [eq] at bound
  refine bound.trans_lt (((mul_le_mul_of_nonneg_right (by linarith : q≤q+1)
    (add_nonneg hu.le s.budget_pos.le)).trans_lt
      (mul_lt_mul_of_pos_left s.budget_small (by linarith : 0<q+1))).trans_le ?_)
  exact hδ

/-- The family order is fixed w, then u positive and sufficiently small,
then every requested auxiliary ε. The SAME mark L is chosen for phase,
physical reflection and the canonical-row mass bound. -/
theorem r102_small_positive_generic_probe_family
    (finite : R102OriginalAnchoredSpectralTraceInput)
    {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) {C : ℝ→ℝ} {D : Kern}
    (reflection : R102OriginalSummableOscillatorReflectionInput Γ hb)
    (ref : RayClock β C D 1) (χ1 : (∫ t in 0..β,C t)<1) :
    let χ := ∫ t in 0..β,C t
    let δ := (1-χ)^2/(χ*(β*(2/β^2))+1)
    ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ,
        χ*(∫ t in 0..β,s.external t)<(1-χ)^2 := by
  intro χ δ w hw
  have χ0 : 0≤χ := intervalIntegral.integral_nonneg hb.le (fun t _=>(ref.bound t).1)
  have q : 0<χ*(β*(2/β^2))+1 := by positivity
  have δpos : 0<δ := div_pos (pow_pos (sub_pos.mpr χ1) 2) q
  have hδ : (χ*(β*(2/β^2))+1)*δ=(1-χ)^2 := by
    dsimp only [δ]
    field_simp [q.ne']
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds δpos)] with u h₁ h₂
  intro ε he
  have hu : 0<u := h₁
  obtain ⟨s⟩ := r102_small_positive_generic_probe finite hg hb reflection hu hw he (show u<δ from h₂)
  exact ⟨s,r102_small_probe_external_mass s χ0 hδ.le hu⟩

/-- Supply pointwise marked retained physics at the picked mark only.
The provided property P does not have to hold at a different chosen
L or a different sample. This is the exact family shape of the pressure
receiver, with the residual same-K physical statement kept explicit. -/
theorem r102_attach_on_chosen_positive_generic_family
    {Γ β δ : ℝ} {hb : 0<β} (P : Kern→Prop)
    (f : ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ,
        P (u • probeMark hb w+s.L)) :
    ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ L,PositiveHarmonics hb ε L ∧
        let K := u • probeMark hb w+L
        R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K ∧
          R102MarkedFiniteHalfReflection Γ β 0 K ∧ P K := by
  intro w hw
  filter_upwards [f w hw] with u hu ε he
  obtain ⟨s,h⟩ := hu ε he
  exact ⟨s.L,s.aux,s.phase,s.half_reflection,h⟩

#print axioms r102_small_positive_generic_probe
#print axioms r102_small_probe_external_mass
#print axioms r102_small_positive_generic_probe_family
#print axioms r102_attach_on_chosen_positive_generic_family
end SK
