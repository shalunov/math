module

public import MarkedPair

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Paper3.UnfrozenUpper

def closeMarked (L eta : ℝ) (B : Set ℝ) : Set Paper3.Loop :=
  {ω | ∃ i j : ℕ, i<2*ω.2.1 ∧ j<2*ω.2.1 ∧ j≠ i ∧
    (ω.2.2 i,ω.2.2 j) ∈ pairNear L eta B}

theorem closeMarked_meas {L eta : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (closeMarked L eta B) := by
  have he : closeMarked L eta B =
    ⋃ i : ℕ, ⋃ j : ℕ, {ω : Paper3.Loop | i<2*ω.2.1 ∧ j<2*ω.2.1 ∧ j≠i} ∩
      (fun ω : Paper3.Loop => (ω.2.2 i,ω.2.2 j)) ⁻¹' pairNear L eta B := by
    ext ω
    simp [closeMarked, and_assoc]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  have h : MeasurableSet {k : ℕ | i<2*k ∧ j<2*k ∧ j≠i} := (Set.to_countable _).measurableSet
  exact (h.preimage measurable_snd.fst).inter
    ((pairNear_meas hB L eta).preimage
      (show Measurable (fun ω : Paper3.Loop => (ω.2.2 i,ω.2.2 j)) from
        measurable_snd.snd.eval.prodMk measurable_snd.snd.eval))

abbrev Labels (m : ℕ) := Σ i : Fin m, {j : Fin m // j ≠ i}

theorem labels_card (m : ℕ) : Fintype.card (Labels m) = m*(m-1) := by
  rw [Fintype.card_sigma]
  have hh (i : Fin m) : Fintype.card {j : Fin m // j ≠ i} = m-1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin m => j=i),Fintype.card_subtype_eq,Fintype.card_fin]
  simp [hh]

theorem encode_closeMarked (L eta : ℝ) (B : Set ℝ) (k : ℕ) (b : Bool) :
    Paper3.encode k b ⁻¹' closeMarked L eta B =
      ⋃ a : Labels (2*k), (fun u : Fin (2*k) → ℝ => (u a.1,u a.2.val)) ⁻¹' pairNear L eta B := by
  ext u
  simp only [Set.mem_preimage,Set.mem_iUnion,closeMarked,Set.mem_setOf_eq]
  constructor
  · rintro ⟨i,j,hi,hj,hne,hp⟩
    change i<2*k at hi
    change j<2*k at hj
    refine ⟨⟨⟨i,hi⟩,⟨⟨j,hj⟩,fun h=>hne (congrArg Fin.val h)⟩⟩,?_⟩
    simpa [Paper3.encode,hi,hj] using hp
  · rintro ⟨⟨i,j⟩,h⟩
    refine ⟨i,j.val,i.isLt,j.val.isLt,fun h'=>j.prop (Fin.ext h'),?_⟩
    simpa [Paper3.encode,i.isLt,j.val.isLt] using h

theorem closeMarked_cube {L eta : ℝ} (hL : 0≤L) (heta : 0≤eta)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) (k : ℕ) (b : Bool) :
    (Paper3.cube L k).map (Paper3.encode k b) (closeMarked L eta B) ≤
      (((2*k)*((2*k)-1):ℕ):ℝ≥0∞) *
      (ENNReal.ofReal (L^(2*k-2)) * (volume B * ENNReal.ofReal (6*eta))) := by
  rw [Measure.map_apply (Paper3.encode_meas k b) (closeMarked_meas hB),encode_closeMarked]
  refine (measure_iUnion_le _).trans ?_
  have hm (a : Labels (2*k)) := marked_pair_cube
    (i:=a.1) (j:=a.2.val) hL heta hB hBL a.2.prop.symm
  refine (ENNReal.tsum_le_tsum hm).trans_eq ?_
  simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, labels_card]

theorem marks_factor (L G w eta : ℝ) (k : ℕ) :
  (G^(2*(k+1))/((2*(k+1)).factorial:ℝ)/2) *
     (((2*(k+1))*((2*(k+1))-1):ℕ):ℝ) * (L^(2*k)* (w*(6*eta))) * 2 =
    (G^2*w*(6*eta)) * ((L*G)^(2*k)/((2*k).factorial:ℝ)) := by
  have hc : 2*(k+1) = (2*k+1)+1 := by omega
  have hd : 2*(k+1)-1 = 2*k+1 := by omega
  rw [hd,Nat.cast_mul,hc,Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,
    pow_succ G,pow_succ G,mul_pow]
  push_cast
  field_simp
  <;> ring

/-- Uniform near-pair mass bound in the actual bare measure, summed over
    every even jump count. The factor 6 (instead of the sharp factor 2)
    only charges width error and does not affect the coefficient. -/
theorem closeMarked_bare {L Γ eta : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (heta : 0≤eta)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) :
    Paper3.bare L Γ (closeMarked L eta B) ≤
      ENNReal.ofReal (Γ^2*volume.real B*(6*eta)*Real.cosh (L*Γ)) := by
  let w := volume.real B
  have hw : 0≤w := measureReal_nonneg
  have hw' : volume B = ENNReal.ofReal w :=
    (ofReal_measureReal (ne_of_lt ((measure_mono hBL).trans_lt measure_Icc_lt_top))).symm
  let weight (k : ℕ) := ENNReal.ofReal (Γ^(2*k) / ((2*k).factorial:ℝ) / 2)
  let v (k : ℕ) := ENNReal.ofReal ((Γ^2*w*(6*eta)) * ((L*Γ)^(2*k)/((2*k).factorial:ℝ)))
  have hsum := (Paper3.even_exp (L*Γ)).mul_left (Γ^2*w*(6*eta))
  have hv : (∑' k, v k) = ENNReal.ofReal (Γ^2*w*(6*eta)*Real.cosh (L*Γ)) := by
    dsimp [v]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum.summable, hsum.tsum_eq]
  unfold Paper3.bare
  rw [Measure.sum_apply _ (closeMarked_meas hB)]
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hstatic (b : Bool) :
      (Paper3.cube L 0).map (Paper3.encode 0 b) (closeMarked L eta B) = 0 := by
    apply le_antisymm _ bot_le
    simpa using closeMarked_cube hL heta hB hBL 0 b
  rw [hstatic false,hstatic true,add_zero,mul_zero,zero_add,← hv]
  apply ENNReal.tsum_le_tsum
  intro k
  let m : ℕ := 2*(k+1)
  let a : ℝ := Γ^m/(m.factorial:ℝ)/2
  let u : ℝ := (L^(2*k))* (w*(6*eta))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hm : m-2=2*k := by dsimp [m]; omega
  have hmark (b : Bool) :
      (Paper3.cube L (k+1)).map (Paper3.encode (k+1) b) (closeMarked L eta B) ≤
        ((m*(m-1):ℕ):ℝ≥0∞) * ENNReal.ofReal u := by
    have hb := closeMarked_cube hL heta hB hBL (k+1) b
    change _ ≤ ((m*(m-1):ℕ):ℝ≥0∞) *
      (ENNReal.ofReal (L^(m-2)) * (volume B * ENNReal.ofReal (6*eta))) at hb
    rw [hm,hw',← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul (pow_nonneg hL _)] at hb
    exact hb
  change ENNReal.ofReal a *
      ((Paper3.cube L (k+1)).map (Paper3.encode (k+1) false) _ +
      (Paper3.cube L (k+1)).map (Paper3.encode (k+1) true) _) ≤ v k
  have hh0 : ENNReal.ofReal a *
       ((Paper3.cube L (k+1)).map (Paper3.encode (k+1) false) (closeMarked L eta B) +
       (Paper3.cube L (k+1)).map (Paper3.encode (k+1) true) (closeMarked L eta B)) ≤
       (ENNReal.ofReal a) *
       (((m*(m-1):ℕ):ℝ≥0∞)*ENNReal.ofReal u +
        (((m*(m-1):ℕ):ℝ≥0∞)*ENNReal.ofReal u)) := by
    gcongr
    exacts [hmark false,hmark true]
  refine hh0.trans_eq ?_
  dsimp [v]
  have hh : (ENNReal.ofReal a) *
       (((m*(m-1):ℕ):ℝ≥0∞)*ENNReal.ofReal u +
        (((m*(m-1):ℕ):ℝ≥0∞)*ENNReal.ofReal u)) =
       ENNReal.ofReal (a*((m*(m-1):ℕ):ℝ)*u*2) := by
    have ha : 0≤a := by dsimp [a]; positivity
    have hb : 0 ≤ ((m*(m-1):ℕ):ℝ) := by positivity
    have hac : 0 ≤ a*((m*(m-1):ℕ):ℝ) := by positivity
    have hacu : 0 ≤ a*((m*(m-1):ℕ):ℝ)*u := by positivity
    rw [ENNReal.ofReal_mul hacu,ENNReal.ofReal_mul hac,ENNReal.ofReal_mul ha,
      ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
    ring
  rw [hh]
  exact congrArg ENNReal.ofReal (marks_factor L Γ w eta k)

end Paper3.UnfrozenUpper
