module

public import SKR102OriginalRootedTaggedTraceCore
public import SKR102Pass19RootedOriginalScalarNumerator
public import SKR102PhysicalMarkedTransverseGauge
public import SKProbeTrace

@[expose] public section


noncomputable section
open Micro Set MeasureTheory Filter Finset WardSpectral
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical BigOperators
namespace SK.Slab18

variable {n m : ℕ} {β s : ℝ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The exact tagged scalar weight on the actual two-pin tape agrees
with the independent Pass19 path-side scalar numerator. The only
reindexing is the already checked original initial/first-terminal pin. -/
theorem rooted_tagged_mass_eq_pass19_numerator (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) :
    taggedMassTrace hn Γ hs ht G a w hw S c r A B =
      SK.Slab19.rootedOriginalScalarNumerator hn Γ hs ht G a w hw S c r A B := by
  unfold taggedMassTrace SK.Slab19.rootedOriginalScalarNumerator SK.r102ClosedTwoSlabScalarSum
  apply tsum_congr
  intro x
  apply tsum_congr
  intro p
  congr 1
  unfold taggedMassRead
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [inside p.1 p.2 β s] with z hz
  obtain ⟨h0,h1⟩ := r102_original_labeled_root_and_cut_pins hs.le ht.le x l k z hz.1 hz.2
  rw [r102_first_tag_terminal_exact] at h1
  by_cases h : ∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits k j)
  · simp only [if_pos h,h0,h1]
    congr 1
    unfold bathRead SK.r102ReplicatedOriginalTwoSlabWord SK.r102OriginalTwoSlabScalarWord
    simp only [dif_pos hz.1,dif_pos hz.2,drive_native,SK.Slab19.force,SK.Slab19.amp,singleWord,oneSector]
    rfl
  · simp only [if_neg h,mul_zero]

/-- Original same-amplitude full thermal normalization, keeping the
very eigenframe chosen by the actual full-heat certificate. This uses
Pass19's raw mark and scalar word, not an older competing adapter. -/
theorem rooted_pass19_same_frame_denominator (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    {K : Kern} (hK : SK.r102ReplicatedSlabRawMark β s w (SK.Slab19.force β a w)
      (SK.Slab19.amp m 1) (SK.Slab19.amp m 1) =ᵐ[clock2] K)
    (b : Frame17 n m) (e : Index n m→ℝ) {M : ℝ} (lo : ∀i,-M≤e i)
    (hSpec : spectral Γ β G a w 1 b e)
    (hHeat : ∀ x u,0≤u → HasSum (fun k=>dysonWord
      (r102OriginalUnperturbedSlabHeat (rate_pos hw) (drive n β a w 1) Prod.fst (energy G))
      (insert n m Γ) x k u) (spectralOrbit b e lo u x)) :
    (∑' i,Real.exp (-β*e i))=freeFactor n Γ β w * volumeZ Γ β 1 0 K G := by
  let T := spectralOrbit b e lo
  let R : Frame17 n m := r102CommonSpinOccupationBasis
  let D := slabFrame β a w 1 n
  let f := drive n β a w 1
  have hp := rate_pos (n:=n) hw
  have H := r102_original_two_slab_offset_bounds hp f f (energy G) (energy G)
  have hu : ∀ x,HasSum (fun k=>dysonWord (r102SpinBathSlabHeat hp D H.2.1)
      (Γ • ∑ i,r102LabeledSpinFlip i) x k s) (T s x) := by
    intro x
    rw [show D=slabFrame β a w 1 n by rfl,slabFrame,bound_change]
    exact hHeat x s hs.le
  have hv : ∀ x,HasSum (fun k=>dysonWord (r102SpinBathSlabHeat hp D H.2.2)
      (Γ • ∑ i,r102LabeledSpinFlip i) x k (β-s)) (T (β-s) x) := by
    intro x
    rw [show D=slabFrame β a w 1 n by rfl,slabFrame,bound_change]
    exact hHeat x (β-s) (sub_nonneg.mpr ht.le)
  have hei := trace_join hp R D D H.1 H.2.1 H.2.2 r102LabeledSpinFlip
    r102_labeled_spin_flip_norm_le Γ hs (sub_pos.mpr ht) (T s) (T (β-s)) hu hv
  dsimp only at hei
  rw [show s+(β-s)=β by ring] at hei
  have hTrace : (∑' i,⟪R i,T (β-s) (T s (R i))⟫_ℝ) =
      labeledTrace Γ β G a w hw s 1 1 := hei.2
  have hD := diagonal_reduce b e (mixed_hasSum b b R e e lo lo hSpec.2.1 hSpec.2.1 hs ht)
  have eMass : massTrace hn Γ hs ht G a w hw S 1 1 =
      SK.r102ClosedTwoSlabScalarSum Γ β s
        (SK.r102ReplicatedOriginalTwoSlabWord hn hs ht hw S (SK.Slab19.force β a w)
          (SK.Slab19.amp m 1) (SK.Slab19.amp m 1) G) := by
    rw [calibrated_sum]
    rfl
  have E := SK.r102_original_summed_two_slab_scalar_words hn hΓ hs ht hw S
    (SK.Slab19.force β a w) (SK.Slab19.amp m 1) (SK.Slab19.amp m 1) hK G
  unfold SK.r102CommonSlabSpinBathZfree at E
  rw [common_prefactor] at E
  have hC : 0<freeFactor n Γ β w := mul_pos (Micro.partition_pos (basis (0 : Cube n→ℝ) Γ) β)
    (r102_free_bath_partition_pos (Ω:=fun j : Mode n m=>w j.2) (fun j=>hw j.2) (hs.trans ht))
  have hMass : (massTrace hn Γ hs ht G a w hw S 1 1).toReal =
      freeFactor n Γ β w * volumeZ Γ β 1 0 K G := by
    rw [eMass,←E,ENNReal.toReal_ofReal (mul_nonneg hC.le (volume_pos hΓ (hs.trans ht) 1 0 K G).le)]
  exact hD.trans (hTrace.trans ((scalar_total hn Γ hs ht G a w hw S hS 1 1).trans
    ((mass_total hn hΓ hs ht G a w hw S hS 1 1).2.trans hMass)))

/-- Exact normalized original rooted film trace on the same frame that
the gauge module already owns. There is no arbitrary clock translation
and no comparison of different spectral witnesses. -/
theorem rooted_film_trace_pass19_quotient (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    {K : Kern} (hK : SK.r102ReplicatedSlabRawMark β s w (SK.Slab19.force β a w)
      (SK.Slab19.amp m 1) (SK.Slab19.amp m 1) =ᵐ[clock2] K)
    (v : Cube n) (θ : ℝ) (b : Frame17 n m) (e : Index n m→ℝ) {M : ℝ} (lo : ∀i,-M≤e i)
    (hSpec : spectral Γ β G a w 1 b e)
    (hHeat : ∀ x u,0≤u → HasSum (fun k=>dysonWord
      (r102OriginalUnperturbedSlabHeat (rate_pos hw) (drive n β a w 1) Prod.fst (energy G))
      (insert n m Γ) x k u) (spectralOrbit b e lo u x)) :
    let R : Frame17 n m := r102CommonSpinOccupationBasis
    let T := spectralOrbit b e lo
    (∫ H,Real.exp (θ*(film v H 0-film v H s)) ∂tiltedPathLaw Γ β K G) =
      (∑' i,⟪R i,T (β-s) (r102FilmGaugeOp v (-θ) (T s (r102FilmGaugeOp v θ (R i))))⟫_ℝ) /
      (∑' i,Real.exp (-β*e i)) := by
  intro R T
  let A (x : Cube n) := Real.exp (θ*r102FilmFieldSum v x)
  let B (x : Cube n) := Real.exp ((-θ)*r102FilmFieldSum v x)
  let C₀ : ℝ := ∑ x,A x
  let C₁ : ℝ := ∑ x,B x
  have hAp (x : Cube n) : 0≤A x := (Real.exp_pos _).le
  have hBp (x : Cube n) : 0≤B x := (Real.exp_pos _).le
  have hC₀ : 0≤C₀ := Finset.sum_nonneg fun x _=>hAp x
  have hC₁ : 0≤C₁ := Finset.sum_nonneg fun x _=>hBp x
  have hA (x : Cube n) : |A x|≤C₀ := by
    rw [abs_of_nonneg (hAp x)]
    exact Finset.single_le_sum (fun y _=>hAp y) (mem_univ x)
  have hB (x : Cube n) : |B x|≤C₁ := by
    rw [abs_of_nonneg (hBp x)]
    exact Finset.single_le_sum (fun y _=>hBp y) (mem_univ x)
  have eA : r102OriginalSpinTag (J:=Mode n m) A C₀ hC₀ hA=r102FilmGaugeOp v θ := by
    ext u : 1
    apply lp.ext
    funext i
    rw [r102_original_spin_tag_at,r102_film_gauge_at]
  have eB : r102OriginalSpinTag (J:=Mode n m) B C₁ hC₁ hB=r102FilmGaugeOp v (-θ) := by
    ext u : 1
    apply lp.ext
    funext i
    rw [r102_original_spin_tag_at,r102_film_gauge_at]
  have ex (H : History n) :
      Real.exp (θ*(film v H 0-film v H s))=A (spinPath H 0)*B (spinPath H s) := by
    unfold film A B
    simp only [←Real.exp_add]
    change Real.exp (θ*(r102FilmFieldSum v (spinPath H 0)-r102FilmFieldSum v (spinPath H s)))=_
    congr 1
    ring
  simp_rw [ex]
  rw [SK.Slab19.rooted_original_scalar_numerator_quotient hn hΓ hs ht G a w hw S 1 1 hK A B hAp hBp]
  have hNum := physical_rooted_tagged_trace_mass hn hΓ hs ht G a w hw S hS A B hAp hBp hC₀ hC₁ hA hB T hHeat
  dsimp only at hNum
  rw [eA,eB,rooted_tagged_mass_eq_pass19_numerator hn Γ hs ht G a w hw S 1 1 A B] at hNum
  have hDen := rooted_pass19_same_frame_denominator hn hΓ hs ht G a w hw S hS hK b e lo hSpec hHeat
  rw [hNum,hDen]

/-- The stationary physical mark is the exact native mode sum: use the
checked Pass19 static raw calibration at zero modulation and at the
same genuine physical rooted cutoff, not a rotated interval. -/
theorem rooted_pass19_static_raw (hb : 0<β) (a w : Fin (m+1)→ℝ)
    (ha : ∀j,0<a j) (hw : ∀j,0<w j) :
    SK.r102ReplicatedSlabRawMark β s w (SK.Slab19.force β a w)
      (SK.Slab19.amp m 1) (SK.Slab19.amp m 1) =ᵐ[clock2]
      (∑ i,a i • probeMark hb (w i) : Kern) := by
  have h := SK.Slab19.static_raw hb a w ha hw (s/β) 0 (0:Fin 2)
  have hs : β*(s/β)=s := by field_simp [hb.ne']
  rw [hs] at h
  simp only [r102SlabStaticMark,r102SlabCouplingFactor,if_true,zero_mul,add_zero,one_pow,mul_one] at h
  rw [Fin.sum_univ_succ,add_comm (a 0 • probeMark hb (w 0))]
  exact h

end SK.Slab18


