module
public import SKClonePinIdentification

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

def cloneCanonicalGrid {β : ℝ} (D : Kern) : GridSpace β :=
  fun p=>⟨cloneRetainedPhysicalPin β p.1.val p.2.val D,abs_le.mp (clone_clip_abs _)⟩

/-- A measurable globally continuous lag chosen from the same
physical retained block, via the genuine original dyadic clock
and the exact 2Γ extension. No measurable choice of a spin-glass
optimizer or of a new row is involved. -/
def cloneCanonicalLag (Γ : ℝ) {β : ℝ} (hβ : 0<β) (D : Kern) (t : ℝ) : ℝ :=
  profile Γ hβ (cloneCanonicalGrid D) t

theorem clone_canonical_lag_cont {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) :
    Continuous (cloneCanonicalLag Γ hβ D) :=
  profile_cont hΓ hβ (cloneCanonicalGrid D)

theorem clone_canonical_lag_meas {Γ β : ℝ} (hβ : 0<β) (t : ℝ) :
    Measurable (fun D : Kern=>cloneCanonicalLag Γ hβ D t) := by
  have hG : Measurable (cloneCanonicalGrid (β:=β)) :=
    measurable_pi_lambda _ (fun j=>(clone_retained_physical_pin_meas β j.1.val j.2.val).subtype_mk)
  exact (profile_meas Γ hβ t).comp hG

theorem clone_profile_from_tick_samples {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (z z' : GridSpace β)
    (hTick : ∀ a : Tick β,readQ z' (origin hβ) a = profile Γ hβ z a.val) :
    EqOn (profile Γ hβ z') (profile Γ hβ z) (Icc (0:ℝ) β) := by
  intro t ht
  apply le_antisymm
  · have hV : Tendsto (fun k=>profile Γ hβ z (lowerTick hβ k t).val +
      2*Γ*|t-(lowerTick hβ k t).val|) atTop (𝓝 (profile Γ hβ z t)) := by
      have ha := lower_tendsto hβ ht
      have hb := ((tendsto_const_nhds (x:=t)).sub ha).abs.const_mul (2*Γ)
      simpa only [Function.comp_apply,sub_self,abs_zero,mul_zero,add_zero] using
        ((profile_cont hΓ hβ z).continuousAt.tendsto.comp ha).add hb
    exact ge_of_tendsto' hV (fun k=>by
      rw [← hTick]
      exact profile_upper hΓ hβ z' t (lowerTick hβ k t))
  · have hNE : Nonempty (Tick β) := ⟨origin hβ⟩
    unfold profile
    change profile Γ hβ z t ≤ ⨅ a : Tick β,readQ z' (origin hβ) a+2*Γ*|t-a.val|
    apply le_ciInf
    intro a
    rw [hTick]
    have e := (le_abs_self (profile Γ hβ z t-profile Γ hβ z a.val)).trans
      (profile_lip hΓ hβ z t a.val)
    linarith only [e]

theorem clone_canonical_lag_KMS {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    {z : GridSpace β} {D : Kern} {μ : Measure ℝ}
    (hD : unitProfile Γ hβ z =ᵐ[clock2] D)
    (hF : FoldedLaw β (profile Γ hβ z) μ) :
    EqOn (cloneCanonicalLag Γ hβ D) (profile Γ hβ z) (Icc (0:ℝ) β) := by
  apply clone_profile_from_tick_samples hΓ hβ z (cloneCanonicalGrid D)
  intro a
  have e := clone_physical_pin_KMS hΓ hβ (show (0:ℝ)∈Icc (0:ℝ) β from ⟨le_rfl,hβ.le⟩)
    a.property.1 hD hF
  simpa only [readQ,cloneCanonicalGrid,origin,zero_sub,abs_neg,abs_of_nonneg a.property.1.1] using e

theorem clone_retained_pin_is_canonical_lag {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) (j : ℕ)
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    {s t ℓ : ℝ} (hs : s∈Icc (0:ℝ) β) (ht : t∈Icc (0:ℝ) β)
    (hℓ : ℓ∈Icc (0:ℝ) β) (hLag : |s-t|=ℓ ∨ |s-t|=β-ℓ) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      cloneRetainedPhysicalPin β s t (x.1 (j,j)) = cloneCanonicalLag Γ hβ (x.1 (j,j)) ℓ := by
  obtain ⟨η,f,hmap,hm,he⟩ := r102_retained_original_kms hΓ hβ N hN i j hρ
  have hmap' := congrArg (fun q : ProbabilityMeasure CloneRetained=>(q:Measure CloneRetained)) hmap
  have hc : Measurable (fun x : CloneRetained=>x.1 (j,j)) :=
    ((continuous_apply (j,j)).comp (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).measurable
  let P : CloneRetained→Prop := fun x=>cloneRetainedPhysicalPin β s t (x.1 (j,j)) =
    cloneCanonicalLag Γ hβ (x.1 (j,j)) ℓ
  have hP : MeasurableSet {x | P x} :=
    measurableSet_eq_fun ((clone_retained_physical_pin_meas β s t).comp hc)
      ((clone_canonical_lag_meas hβ ℓ).comp hc)
  change ∀ᵐ x ∂(ρ : Measure CloneRetained),P x
  rw [← hmap']
  change ∀ᵐ x ∂((η : Measure (R102RetainedGrid β)).map Prod.fst),P x
  apply (ae_map_iff measurable_fst.aemeasurable hP).mpr
  filter_upwards [he] with x hx
  unfold P
  rw [clone_physical_pin_KMS hΓ hβ hs ht hx.1 hx.2.1,
    clone_canonical_lag_KMS hΓ hβ hx.1 hx.2.1 hℓ]
  rcases hLag with h|h
  · rw [h]
  · rw [h]
    exact clone_folded_profile_symm hβ hx.2.1 hℓ

end SK
end
end
#print axioms SK.clone_canonical_lag_KMS
#print axioms SK.clone_retained_pin_is_canonical_lag
