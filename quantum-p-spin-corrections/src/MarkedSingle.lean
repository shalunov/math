module

public import MarkedMass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Paper3.UnfrozenUpper

def hasMark (B : Set ℝ) : Set Paper3.Loop :=
  {ω | ∃ i : ℕ, i<2*ω.2.1 ∧ ω.2.2 i ∈ B}

theorem hasMark_eq (B : Set ℝ) : hasMark B = (kept Bᶜ)ᶜ := by
  ext ω
  simp [hasMark,kept,not_forall]

theorem hasMark_meas {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (hasMark B) := by
  rw [hasMark_eq]
  exact (kept_meas hB.compl).compl

theorem encode_hasMark (B : Set ℝ) (k : ℕ) (b : Bool) :
    Paper3.encode k b ⁻¹' hasMark B = ⋃ i : Fin (2*k), (Function.eval i) ⁻¹' B := by
  ext u
  simp only [hasMark,Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_iUnion, Function.eval]
  constructor
  · rintro ⟨i,hi,hp⟩
    change i<2*k at hi
    exact ⟨⟨i,hi⟩,by simpa [Paper3.encode,hi] using hp⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,i.isLt,by simpa [Paper3.encode,i.isLt] using hi⟩

theorem marked_eval {L : ℝ} (hL : 0≤L) {B : Set ℝ}
    (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) {m : ℕ} (i : Fin m) :
    let μ := volume.restrict (Icc (0:ℝ) L)
    (Measure.pi (fun _ : Fin m => μ)) ((Function.eval i) ⁻¹' B) =
      ENNReal.ofReal (L^(m-1)) * volume B := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) L)
  change _ = _
  rw [← Measure.map_apply (measurable_pi_apply i) hB,Measure.pi_map_eval, Measure.smul_apply,
    smul_eq_mul,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin]
  have hm : μ Set.univ = ENNReal.ofReal L := by simp [μ,Real.volume_Icc]
  have hμB : μ B = volume B := by dsimp [μ]; rw [Measure.restrict_apply hB,inter_eq_left.mpr hBL]
  rw [hm,hμB, ← ENNReal.ofReal_pow hL]

theorem marked_single_cube {L : ℝ} (hL : 0≤L) {B : Set ℝ}
    (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) (k : ℕ) (b : Bool) :
    (Paper3.cube L k).map (Paper3.encode k b) (hasMark B) ≤
      ((2*k:ℕ):ℝ≥0∞) * (ENNReal.ofReal (L^(2*k-1)) * volume B) := by
  rw [Measure.map_apply (Paper3.encode_meas k b) (hasMark_meas hB),encode_hasMark]
  refine (measure_iUnion_le _).trans_eq ?_
  simp only [Paper3.cube,marked_eval hL hB hBL]
  simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul]

theorem single_factor (L G w : ℝ) (k : ℕ) :
    (G^(2*(k+1))/((2*(k+1)).factorial:ℝ)/2) *
     ((2*(k+1):ℕ):ℝ) * (L^(2*k+1)*w) * 2 =
    (G*w) * ((L*G)^(2*k+1)/((2*k+1).factorial:ℝ)) := by
  have hc : 2*(k+1) = (2*k+1)+1 := by omega
  rw [hc,Nat.factorial_succ,Nat.cast_mul,pow_succ G,mul_pow]
  push_cast
  field_simp
  <;> ring

/-- All paths with a deleted jump have bare mass at most Γ sinh(LΓ)|B|,
    regardless of the arrangement of B and of other jump labels. -/
theorem hasMark_bare {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) :
    Paper3.bare L Γ (hasMark B) ≤ ENNReal.ofReal (Γ*volume.real B*Real.sinh (L*Γ)) := by
  let w := volume.real B
  have hw : 0≤w := measureReal_nonneg
  have hw' : volume B = ENNReal.ofReal w :=
    (ofReal_measureReal (ne_of_lt ((measure_mono hBL).trans_lt measure_Icc_lt_top))).symm
  let v (k : ℕ) := ENNReal.ofReal ((Γ*w) * ((L*Γ)^(2*k+1)/((2*k+1).factorial:ℝ)))
  have hsum := (Real.hasSum_sinh (L*Γ)).mul_left (Γ*w)
  have hv : (∑' k, v k) = ENNReal.ofReal (Γ*w*Real.sinh (L*Γ)) := by
    dsimp [v]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum.summable, hsum.tsum_eq]
  unfold Paper3.bare
  rw [Measure.sum_apply _ (hasMark_meas hB)]
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hstatic (b : Bool) :
      (Paper3.cube L 0).map (Paper3.encode 0 b) (hasMark B) = 0 := by
    apply le_antisymm _ bot_le
    simpa using marked_single_cube hL hB hBL 0 b
  rw [hstatic false,hstatic true,add_zero,mul_zero,zero_add,← hv]
  apply ENNReal.tsum_le_tsum
  intro k
  let m : ℕ := 2*(k+1)
  let a : ℝ := Γ^m/(m.factorial:ℝ)/2
  let u : ℝ := L^(2*k+1)*w
  have hu : 0≤u := by dsimp [u]; positivity
  have hm : m-1=2*k+1 := by dsimp [m]; omega
  have hmark (b : Bool) :
      (Paper3.cube L (k+1)).map (Paper3.encode (k+1) b) (hasMark B) ≤
        (m:ℝ≥0∞) * ENNReal.ofReal u := by
    have hb := marked_single_cube hL hB hBL (k+1) b
    change _ ≤ (m:ℝ≥0∞)*(ENNReal.ofReal (L^(m-1))*volume B) at hb
    rw [hm,hw',← ENNReal.ofReal_mul (pow_nonneg hL _)] at hb
    exact hb
  change ENNReal.ofReal a *
    ((Paper3.cube L (k+1)).map (Paper3.encode (k+1) false) _ +
    (Paper3.cube L (k+1)).map (Paper3.encode (k+1) true) _) ≤ v k
  have hh0 : ENNReal.ofReal a *
       ((Paper3.cube L (k+1)).map (Paper3.encode (k+1) false) (hasMark B) +
       (Paper3.cube L (k+1)).map (Paper3.encode (k+1) true) (hasMark B)) ≤
       (ENNReal.ofReal a) * ((m:ℝ≥0∞)*ENNReal.ofReal u + (m:ℝ≥0∞)*ENNReal.ofReal u) := by
    gcongr
    exacts [hmark false,hmark true]
  refine hh0.trans_eq ?_
  dsimp [v]
  have hh : (ENNReal.ofReal a) * ((m:ℝ≥0∞)*ENNReal.ofReal u + (m:ℝ≥0∞)*ENNReal.ofReal u) =
       ENNReal.ofReal (a*(m:ℝ)*u*2) := by
    have ha : 0≤a := by dsimp [a]; positivity
    have hac : 0 ≤ a*(m:ℝ) := by positivity
    have hacu : 0 ≤ a*(m:ℝ)*u := by positivity
    rw [ENNReal.ofReal_mul hacu,ENNReal.ofReal_mul hac,ENNReal.ofReal_mul ha,
      ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
    ring
  rw [hh]
  exact congrArg ENNReal.ofReal (single_factor L Γ w k)

end Paper3.UnfrozenUpper
