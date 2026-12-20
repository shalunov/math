module

public import SKR102FixedLabeledOscillatorWord
public import SKOriginalExactCircleMatching
public import SKR102LabeledSlabCells
public import SKR102OriginalRatePActionBridge
import all SKOriginalRealClockAction
import all SKR102OriginalRatePActionBridge
public import SKR102IntervalOscillatorModulation

@[expose] public section


-- Source unit SKR102FixedLabeledFoldedAction

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] {Ω : J→ℝ}

def r102WeightedSiteForce {N : ℕ} (Ω g : J→ℝ) (site : J→Fin N)
    (x : Cube N) (amp : J→ℝ) : J→ℝ :=
  r102SiteForce Ω (fun j=>amp j*g j) site x

/-- In the original periodic covariance the left and right marks attach
to their own pins. Each mode is driven by its actual site, with no
site average and no replacement of cross-slab products by squares. -/
def r102WeightedFoldedCells {N k : ℕ} (Ω g : J→ℝ) (site : J→Fin N)
    (D : Fin (k+1)→ℝ) (s : Fin (k+1)→Cube N) (amp : Fin (k+1)→J→ℝ) : ℝ :=
  ∑ l,(∑ i,∑ j, (amp i l*physicalSpinSign (s i (site l)))*
    (amp j l*physicalSpinSign (s j (site l)))*
    commonRingCellBlock (fun t=>g l^2*SKFock.periodicOsc (Ω l) (∑ k,D k) t) D i j)/2

theorem r102_weighted_force_action_folded {N k : ℕ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (site : J→Fin N) (D : Fin (k+1)→ℝ) (hD : ∀i,0<D i)
    (s : Fin (k+1)→Cube N) (amp : Fin (k+1)→J→ℝ) :
    r102VariableModeAction Ω D (fun i=>r102WeightedSiteForce Ω g site (s i) (amp i)) =
      r102WeightedFoldedCells Ω g site D s amp := by
  have factor (i : Fin (k+1)) (l : J) :
      r102WeightedSiteForce Ω g site (s i) (amp i) l =
      amp i l*physicalSpinForce Ω g (s i (site l)) l := by
    unfold r102WeightedSiteForce r102SiteForce physicalSpinForce
    ring
  have term (l : J) (i j : Fin (k+1)) :
      r102WeightedSiteForce Ω g site (s i) (amp i) l*
      r102WeightedSiteForce Ω g site (s j) (amp j) l*actualContinuousGreenBlock (Ω l) D i j =
      (amp i l*physicalSpinSign (s i (site l)))*(amp j l*physicalSpinSign (s j (site l)))*
        commonRingCellBlock (fun t=>g l^2*SKFock.periodicOsc (Ω l) (∑ k,D k) t) D i j := by
    rw [factor,factor,←actual_folded_calendar_block (hΩ l) (g l) D hD i j]
    have e := physical_force_product hΩ g (s i (site l)) (s j (site l)) l
    calc
      _ = amp i l*amp j l*(physicalSpinForce Ω g (s i (site l)) l*
        physicalSpinForce Ω g (s j (site l)) l)*actualContinuousGreenBlock (Ω l) D i j := by ring
      _ = _ := by rw [e]; ring
  simp_rw [r102VariableModeAction,r102WeightedFoldedCells,term]

private theorem r102_clock_sum_pos (d : ℕ→{t : ℝ // 0<t}) (k : ℕ) :
    0<orderedClockSum (fun i=>d i) k :=
  Finset.sum_pos (fun i _=>(d i).property) (⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩)

private theorem r102_remove_zero_point (E : ℕ→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) :
    r102NormalOrderDiagonalAction Ω E d n =
      orderedClockSum (fun k=>d k) n*zeroPoint Ω-∑ k∈range (n+1),(d k:ℝ)*E k := by
  unfold r102NormalOrderDiagonalAction orderedClockSum
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

/-- Exactly one fixed original labeled spin calendar. The diagonal
energy is the same function on both slabs; every chosen spin label
undergoes the actual coordinate flip. The oscillator strengths are
independently frozen on each slab. Dividing by the single full-circle
normalizer gives the folded static-energy plus two-pin action. The
summation over labeled words is a separate operation. -/
theorem r102_fixed_labeled_two_slab_normalized_fold {N : ℕ} (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (site : J→Fin N) (g amp0 amp1 : J→ℝ) (E : Cube N→ℝ) (s : Cube N)
    (L R : ℕ→Fin N) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) :
    let x := r102FollowLabeledFlips s L
    let y := r102FollowLabeledFlips (x n) R
    let f := fun k=>r102WeightedSiteForce Ω g site (x k) amp0
    let g' := fun k=>r102WeightedSiteForce Ω g site (y k) amp1
    let β := orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m
    let D := fun i : Fin (n+1+m+1)=>twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) n i
    let S := fun i : Fin (n+1+m+1)=>twoSlabLengths x y n i
    let amp := fun i : Fin (n+1+m+1)=>twoSlabLengths (fun _=>amp0) (fun _=>amp1) n i
    (∑' q : J→ℕ,⟪lp.single 2 q (1:ℝ),
      r102FrozenOscillatorWord hΩ U g' (fun k=>E (y k)) e
        (r102FrozenOscillatorWord hΩ U f (fun k=>E (x k)) d (lp.single 2 q (1:ℝ)) n) m⟫_ℝ) /
      originalCommonRingNormalizer Ω β =
      Real.exp (-(∑ k∈range (n+1),(d k:ℝ)*E (x k))-
        (∑ k∈range (m+1),(e k:ℝ)*E (y k))+r102WeightedFoldedCells Ω g site D S amp) := by
  intro x y f g' β D S amp
  have hD (i : Fin (n+1+m+1)) : 0<D i := by
    unfold D twoSlabLengths
    split <;> exact Subtype.property _
  have hF (i : Fin (n+1+m+1)) :
      twoSlabLengths f g' n i=r102WeightedSiteForce Ω g site (S i) (amp i) := by
    unfold f g' S amp twoSlabLengths
    split <;> rfl
  rw [r102_two_slab_fixed_occupation_trace hΩ U f g' (fun k=>E (x k)) (fun k=>E (y k)) d e n m]
  change Real.exp (r102NormalOrderDiagonalAction Ω (fun k=>E (x k)) d n+
      r102NormalOrderDiagonalAction Ω (fun k=>E (y k)) e m+
      r102VariableModeAction Ω D (fun i=>twoSlabLengths f g' n i)) *
      freeSpatialOscillatorFactor Ω β/originalCommonRingNormalizer Ω β=_
  simp_rw [hF]
  rw [r102_weighted_force_action_folded hΩ g site D hD S amp,
    r102_remove_zero_point,r102_remove_zero_point]
  have hp : 0<β := add_pos (r102_clock_sum_pos d n) (r102_clock_sum_pos e m)
  apply (div_eq_iff (originalCommonRingNormalizer_pos hΩ hp).ne').2
  rw [originalCommonRingNormalizer,←mul_assoc,←Real.exp_add]
  congr 2
  unfold β
  ring

#print axioms r102_weighted_force_action_folded
#print axioms r102_fixed_labeled_two_slab_normalized_fold
end SK.PhysicalRenewal.Mehl

-- Source unit SKR102LabeledJoinedCells

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK
open PhysicalRenewal.Mehl

open Lean in
macro "clockPrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKOriginalRealClockAction 0) ++ `SK.PhysicalRenewal.Mehl) ++ f.getId))

def r102SlabClock {p q : ℕ} (d e : ℕ→{t : ℝ // 0<t})
    (i : Fin (p+1+q+1)) : ℝ :=
  twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) p i.val

theorem r102_slab_clock_pos {p q : ℕ} (d e : ℕ→{t : ℝ // 0<t})
    (i : Fin (p+1+q+1)) : 0<r102SlabClock d e i := by
  unfold r102SlabClock twoSlabLengths
  split <;> exact Subtype.property _

theorem r102_slab_clock_sum {p q : ℕ} (d e : ℕ→{t : ℝ // 0<t}) :
    (∑ i : Fin (p+1+q+1),r102SlabClock d e i)=
      orderedClockSum (fun k=>(d k:ℝ)) p+orderedClockSum (fun k=>(e k:ℝ)) q := by
  unfold r102SlabClock
  rw [Fin.sum_univ_eq_sum_range (twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) p)]
  exact twoSlab_clockSum (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) p q

/-- On every gap in the joined original absolute calendar, both
the spin and the constant value of any slab-dependent physical
coupling are the corresponding entries in the same left/right word. -/
theorem r102_labeled_two_slab_cell {N p q : ℕ} {β τ : ℝ}
    (hτ : 0<τ) (hr : τ<β) {a : Fin p→ℝ} {b : Fin q→ℝ}
    (ha : a∈strictAbsoluteCalendar p τ) (hb : b∈strictAbsoluteCalendar q (β-τ))
    (x : Cube N) (L R : ℕ→Fin N) :
    let d := r102PositiveSlabGaps hτ ha
    let e := r102PositiveSlabGaps (sub_pos.mpr hr) hb
    let D (i : Fin (p+1+q+1)) := r102SlabClock d e i
    let S (i : Fin (p+1+q+1)) := twoSlabLengths (r102FollowLabeledFlips x L)
      (r102FollowLabeledFlips (r102FollowLabeledFlips x L p) R) p i.val
    ∀ (i : Fin (p+1+q+1)) (t : ℝ), t∈actualOpenClockCell D i →
      pathAt t x (p+q) (r102LabeledTape (p+q) (Fin.append
        (fun k : Fin p=>L k.val) (fun k : Fin q=>R k.val))
        (joinedPhysicalCutClock p q τ (a,b)))=S i ∧
      (t≤τ ↔ i.val≤p) := by
  intro d e D S i t
  let A := absoluteCalendarGaps p τ a
  let B := absoluteCalendarGaps q (β-τ) b
  have hA (i : Fin (p+1)) : 0<A i := absoluteCalendarGaps_pos p hτ ha i
  have hB (i : Fin (q+1)) : 0<B i := absoluteCalendarGaps_pos q (sub_pos.mpr hr) hb i
  have hτA : (∑ i,A i)=τ := absoluteCalendarGaps_total p τ a
  have DL (i : Fin (p+1)) : D (i.castAdd (q+1))=A i := by
    unfold D r102SlabClock twoSlabLengths
    rw [Fin.val_castAdd,if_pos (Nat.lt_succ_iff.mp i.isLt)]
    exact r102_positive_slab_gap_at hτ ha i
  have DR (i : Fin (q+1)) : D (i.natAdd (p+1))=B i := by
    have hi : ¬p+1+i.val≤p := by omega
    unfold D r102SlabClock twoSlabLengths
    rw [Fin.val_natAdd,if_neg hi,show p+1+i.val-(p+1)=i.val by omega]
    exact r102_positive_slab_gap_at (sub_pos.mpr hr) hb i
  have CL (i : Fin (p+1)) : ringCellStart D (i.castAdd (q+1))=ringCellStart A i := by
    unfold D r102SlabClock
    rw [actual_twoSlab_ring_start_left]
    simp_rw [d,r102_positive_slab_gap_at]
    rfl
  have CR (i : Fin (q+1)) : ringCellStart D (i.natAdd (p+1))=τ+ringCellStart B i := by
    unfold D r102SlabClock
    rw [actual_twoSlab_ring_start_right,r102_positive_slab_clock_total hτ ha]
    simp_rw [e,r102_positive_slab_gap_at]
    rfl
  refine Fin.addCases (m:=p+1) (n:=q+1)
    (motive:=fun i=>∀ t : ℝ, t∈actualOpenClockCell D i →
      pathAt t x (p+q) (r102LabeledTape (p+q) (Fin.append
        (fun k : Fin p=>L k.val) (fun k : Fin q=>R k.val))
        (joinedPhysicalCutClock p q τ (a,b)))=S i ∧ (t≤τ ↔ i.val≤p))
    (fun j t h=>?_) (fun j t h=>?_) i t
  · have ho : t∈actualOpenClockCell A j := by simpa only [actualOpenClockCell,CL,DL] using h
    have h₁ : t≤τ := ho.2.le.trans
      (((clockPrivate ringCell_end_le_total) A (fun i=>(hA i).le) j).trans_eq hτA)
    have h₂ : j.val≤p := Nat.lt_succ_iff.mp j.isLt
    refine ⟨?_,iff_of_true h₁ h₂⟩
    rw [r102_labeled_joined_path_eq_pieces hτ.le hr.le x _ _ (a,b) ha hb t,if_pos h₁,
      r102_labeled_slab_state_on_cell ha x L j ho]
    simp only [S,twoSlabLengths,Fin.val_castAdd,if_pos h₂]
  · have ex : t-τ∈actualOpenClockCell B j := by
      simp only [actualOpenClockCell,CR,DR] at h
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hn := (actualRootedTime_mem_clock B (fun i=>(hB i).le) 0 j).1
    change 0≤ringCellStart B j at hn
    have h₁ : ¬t≤τ := by have hx := ex.1; linarith only [hx,hn]
    have h₂ : ¬(j.natAdd (p+1)).val≤p := by rw [Fin.val_natAdd]; omega
    refine ⟨?_,iff_of_false h₁ h₂⟩
    rw [r102_labeled_joined_path_eq_pieces hτ.le hr.le x _ _ (a,b) ha hb t,if_neg h₁,
      r102_labeled_finish_eq_fixed_word x L a,r102_labeled_slab_state_on_cell hb _ R j ex]
    simp only [S,twoSlabLengths,Fin.val_natAdd]
    have H : ¬p+1+j.val≤p := by omega
    rw [if_neg H,show p+1+j.val-(p+1)=j.val by omega]

end SK

#print axioms SK.r102_slab_clock_sum
#print axioms SK.r102_labeled_two_slab_cell

-- Source unit SKR102LabeledCellIntegrals

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK
open PhysicalRenewal.Mehl

open Lean in
macro "clockPairPrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKOriginalRealClockAction 0) ++ `SK.PhysicalRenewal.Mehl) ++ f.getId))

/-- The length-weighted static diagonal in an unchanged physical clock.
The finite atoms at cuts contribute no Lebesgue mass. -/
theorem r102_cell_static_integral {k : ℕ} {β : ℝ} (D : Fin (k+1)→ℝ)
    (hD : ∀ i,0<D i) (hβ : ∑ i,D i=β)
    (P : ℝ→ℝ) (c : Fin (k+1)→ℝ)
    (hP : ∀ i t,t∈actualOpenClockCell D i → P t=c i) :
    (∫ t in Icc 0 β,P t)=∑ i,D i*c i := by
  let M (i : Fin (k+1)) := (volume : Measure ℝ).restrict (actualOpenClockCell D i)
  let (i : Fin (k+1)) : IsFiniteMeasure (M i) := by
    apply isFiniteMeasure_restrict.mpr
    rw [actualOpenClockCell,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hM : (volume : Measure ℝ).restrict (Icc 0 β)=∑ i,M i := by
    rw [←hβ]
    exact actualClockCell_measure_partition D (fun i=>(hD i).le)
  have hE (i : Fin (k+1)) : P =ᵐ[M i] fun _=>c i := by
    filter_upwards [ae_restrict_mem (μ:=volume)
      (measurableSet_Ioo (a:=ringCellStart D i) (b:=ringCellStart D i+D i))] with t ht
    exact hP i t ht
  rw [hM,integral_finsetSum_measure (fun i _=>(integrable_const (c i)).congr (hE i).symm)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (hE i),integral_const]
  simp [M,actualOpenClockCell,measureReal_def,Real.volume_Ioo,(hD i).le,smul_eq_mul]

/-- All pairs of genuine clock cells, including *cross-slab* pairs,
retain the product of their own coupling and spin signs. -/
theorem r102_cell_weighted_pair_integral {k : ℕ} {β : ℝ} (D : Fin (k+1)→ℝ)
    (hD : ∀ i,0<D i) (hβ : ∑ i,D i=β)
    (P : ℝ→ℝ) (c : Fin (k+1)→ℝ)
    (hP : ∀ i t,t∈actualOpenClockCell D i → P t=c i)
    {K : ℝ→ℝ} (hK : Measurable K) {B : ℝ} (hB : ∀ t,|K t|≤B) :
    (∫ w : ℝ×ℝ,P w.1*P w.2*K (w.2-w.1)
      ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β)))) =
      ∑ i,∑ j,c i*c j*commonRingCellBlock K D i j := by
  let M (i : Fin (k+1)) := (volume : Measure ℝ).restrict (actualOpenClockCell D i)
  let F (w : ℝ×ℝ) := P w.1*P w.2*K (w.2-w.1)
  let (i : Fin (k+1)) : IsFiniteMeasure (M i) := by
    apply isFiniteMeasure_restrict.mpr
    rw [actualOpenClockCell,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hM : (volume : Measure ℝ).restrict (Icc 0 β)=∑ i,M i := by
    rw [←hβ]
    exact actualClockCell_measure_partition D (fun i=>(hD i).le)
  have hEq (i j : Fin (k+1)) :
      F =ᵐ[(M i).prod (M j)] (fun w=>c i*c j*K (w.2-w.1)) := by
    have hm : MeasurableSet (actualOpenClockCell D i ×ˢ actualOpenClockCell D j) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have he : ∀ᵐ w ∂(M i).prod (M j),
        w.1∈actualOpenClockCell D i ∧ w.2∈actualOpenClockCell D j :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hm).mpr (by
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Ioo (a:=ringCellStart D i) (b:=ringCellStart D i+D i))] with u hu
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Ioo (a:=ringCellStart D j) (b:=ringCellStart D j+D j))] with v hv
        exact ⟨hu,hv⟩)
    filter_upwards [he] with w hw
    simp only [F,hP i w.1 hw.1,hP j w.2 hw.2]
  have hInt (i j : Fin (k+1)) : Integrable F ((M i).prod (M j)) :=
    (((clockPairPrivate original_kernel_bound_integrable) hK hB).const_mul (c i*c j)).congr
      (hEq i j).symm
  change (∫ w,F w ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β))))=_
  rw [hM,←Measure.sum_fintype M,Measure.prod_sum,Measure.sum_fintype]
  rw [integral_finsetSum_measure (fun (w : Fin (k+1)×Fin (k+1)) _=>hInt w.1 w.2)]
  rw [←Fintype.sum_prod_type']
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_congr_ae (hEq w.1 w.2),integral_const_mul,
    (clockPairPrivate original_pair_cell_kernel_integral) D hD hK hB w.1 w.2]

private theorem r102_twoSlab_clock_fin_sum (f g : ℕ→ℝ) (p q : ℕ) :
    (∑ i : Fin (p+1+q+1),twoSlabLengths f g p i.val)
      =(∑ i∈range (p+1),f i)+(∑ i∈range (q+1),g i) := by
  rw [Fin.sum_univ_eq_sum_range (twoSlabLengths f g p)]
  exact twoSlab_clockSum f g p q

/-- Integration of the actual unchanged diagonal potential over the
real joined original path. This is the scalar E of both slab operators,
not a force term and not a slab-dependent tilt. -/
theorem r102_labeled_two_slab_static_energy {N p q : ℕ} {β τ : ℝ}
    (hτ : 0<τ) (hr : τ<β) {a : Fin p→ℝ} {b : Fin q→ℝ}
    (ha : a∈strictAbsoluteCalendar p τ) (hb : b∈strictAbsoluteCalendar q (β-τ))
    (x : Cube N) (L R : ℕ→Fin N) (E : Cube N→ℝ) :
    let d := r102PositiveSlabGaps hτ ha
    let e := r102PositiveSlabGaps (sub_pos.mpr hr) hb
    let y := r102FollowLabeledFlips x L p
    let H := r102TwoSlabJoinedRecord τ x (fun k : Fin p=>L k.val) (fun k : Fin q=>R k.val) (a,b)
    (∫ t in Icc 0 β,E (spinPath H t))=
      (∑ k∈range (p+1),(d k:ℝ)*E (r102FollowLabeledFlips x L k))+
      (∑ k∈range (q+1),(e k:ℝ)*E (r102FollowLabeledFlips y R k)) := by
  intro d e y H
  let D (i : Fin (p+1+q+1)) := r102SlabClock d e i
  let S (i : Fin (p+1+q+1)) := twoSlabLengths (r102FollowLabeledFlips x L)
    (r102FollowLabeledFlips y R) p i.val
  have hD : ∀ i,0<D i := r102_slab_clock_pos d e
  have hTot : ∑ i,D i=β := by
    rw [show (∑ i,D i)=τ+(β-τ) by
      rw [r102_slab_clock_sum d e,r102_positive_slab_clock_total hτ ha,
        r102_positive_slab_clock_total (sub_pos.mpr hr) hb]]
    ring
  have P (i) (t) (ht : t∈actualOpenClockCell D i) :
      E (spinPath H t)=E (S i) := by
    apply congrArg E
    exact (r102_labeled_two_slab_cell hτ hr ha hb x L R i t ht).1
  rw [r102_cell_static_integral D hD hTot _ _ P]
  have h (i : Fin (p+1+q+1)) : D i*E (S i)=
      twoSlabLengths (fun k=>(d k:ℝ)*E (r102FollowLabeledFlips x L k))
        (fun k=>(e k:ℝ)*E (r102FollowLabeledFlips y R k)) p i.val := by
    unfold D S r102SlabClock twoSlabLengths
    split <;> rfl
  simp_rw [h]
  exact r102_twoSlab_clock_fin_sum _ _ p q

end SK

#print axioms SK.r102_cell_static_integral
#print axioms SK.r102_cell_weighted_pair_integral
#print axioms SK.r102_labeled_two_slab_static_energy

-- Source unit SKR102OriginalScalarWordTracePath

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK
open PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def r102SlabModeMultiplier (τ : ℝ) (amp0 amp1 : J→ℝ) (j : J) (t : ℝ) : ℝ :=
  if t≤τ then amp0 j else amp1 j

def r102SlabModePath {N : ℕ} (τ : ℝ) (site : J→Fin N) (amp0 amp1 : J→ℝ)
    (H : History N) (j : J) (t : ℝ) : ℝ :=
  r102SlabModeMultiplier τ amp0 amp1 j t*physicalSpinSign (spinPath H t (site j))

def r102SlabPhysicalPairAction {N : ℕ} (β τ : ℝ) (Ω g : J→ℝ)
    (site : J→Fin N) (amp0 amp1 : J→ℝ) (H : History N) : ℝ :=
  ∑ j,(∫ w : ℝ×ℝ,
    r102SlabModePath τ site amp0 amp1 H j w.1*r102SlabModePath τ site amp0 amp1 H j w.2*
      (g j^2*SKFock.periodicOsc (Ω j) β (w.2-w.1))
    ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β))))/2

theorem r102_slab_periodic_mode_meas_bound {β : ℝ} (hβ : 0<β)
    {Ω : ℝ} (hΩ : 0<Ω) (g : ℝ) :
    Measurable (fun t=>g^2*SKFock.periodicOsc Ω β t) ∧
      ∀ t,|g^2*SKFock.periodicOsc Ω β t|≤g^2*(2*(1+1/(Ω*β))) := by
  refine ⟨?_,?_⟩
  · have em : (fun t=> g^2*SKFock.periodicOsc Ω β t)=
        originalFoldedBath (fun _ : Unit=>Ω) (fun _=>g) β := by
      funext t
      simp [originalFoldedBath]
    rw [em]
    exact (original_foldedBath_continuous (fun _=>hΩ) _ hβ).measurable
  · intro t
    have hx := SKFock.physicalCutoffPhase_range hβ t
    rw [SKFock.periodicOsc,abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (SKFock.foldedOsc_nonneg hΩ hβ _))]
    exact mul_le_mul_of_nonneg_left
      (SKFock.foldedOsc_uniform_bound hΩ hβ hx.1 hx.2.le) (sq_nonneg _)

/-- The variable full-ring Green action of one fixed original labeled
word is exactly the continuous pair weight of its actual joined tape.
Each time pin keeps its own coupling; the two cross terms use amp0amp1. -/
theorem r102_labeled_two_slab_pair_weight {N p q : ℕ} {β τ : ℝ}
    (hτ : 0<τ) (hr : τ<β) {a : Fin p→ℝ} {b : Fin q→ℝ}
    (ha : a∈strictAbsoluteCalendar p τ) (hb : b∈strictAbsoluteCalendar q (β-τ))
    (x : Cube N) (L R : ℕ→Fin N) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (site : J→Fin N) (g amp0 amp1 : J→ℝ) :
    let d := r102PositiveSlabGaps hτ ha
    let e := r102PositiveSlabGaps (sub_pos.mpr hr) hb
    let D (i : Fin (p+1+q+1)) := r102SlabClock d e i
    let S (i : Fin (p+1+q+1)) := twoSlabLengths (r102FollowLabeledFlips x L)
      (r102FollowLabeledFlips (r102FollowLabeledFlips x L p) R) p i.val
    let Λ (i : Fin (p+1+q+1)) := twoSlabLengths (fun _=>amp0) (fun _=>amp1) p i.val
    let H := r102TwoSlabJoinedRecord τ x (fun k : Fin p=>L k.val) (fun k : Fin q=>R k.val) (a,b)
    r102SlabPhysicalPairAction β τ Ω g site amp0 amp1 H=r102WeightedFoldedCells Ω g site D S Λ := by
  intro d e D S Λ H
  have hD : ∀ i,0<D i := r102_slab_clock_pos d e
  have ht : ∑ i,D i=β := by
    rw [r102_slab_clock_sum d e,r102_positive_slab_clock_total hτ ha,
      r102_positive_slab_clock_total (sub_pos.mpr hr) hb]
    ring
  have hβ : 0<β := hτ.trans hr
  unfold r102SlabPhysicalPairAction r102WeightedFoldedCells
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have K := r102_slab_periodic_mode_meas_bound hβ (hΩ j) (g j)
  have P (i : Fin (p+1+q+1)) (t : ℝ) (hm : t∈actualOpenClockCell D i) :
      r102SlabModePath τ site amp0 amp1 H j t=Λ i j*physicalSpinSign (S i (site j)) := by
    have ce := r102_labeled_two_slab_cell hτ hr ha hb x L R i t hm
    have he : spinPath H t=S i := ce.1
    simp only [r102SlabModePath,he,r102SlabModeMultiplier,Λ,twoSlabLengths]
    by_cases ht : t≤τ
    · rw [if_pos ht,if_pos (ce.2.mp ht)]
    · rw [if_neg ht,if_neg (fun hp=>ht (ce.2.mpr hp))]
  simpa only [ht] using r102_cell_weighted_pair_integral D hD ht _ _ P K.1 K.2

/-- Exact single-word occupation trace divided by the unique physical
free-bath partition, including the common diagonal potential E and its
literal two-coupling continuous folded path weight. -/
theorem r102_original_labeled_word_trace_path {N p q : ℕ} {β τ : ℝ}
    (hτ : 0<τ) (hr : τ<β) {a : Fin p→ℝ} {b : Fin q→ℝ}
    (ha : a∈strictAbsoluteCalendar p τ) (hb : b∈strictAbsoluteCalendar q (β-τ))
    (x : Cube N) (L R : ℕ→Fin N) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (site : J→Fin N) (g amp0 amp1 : J→ℝ) (E : Cube N→ℝ) :
    let d := r102PositiveSlabGaps hτ ha
    let e := r102PositiveSlabGaps (sub_pos.mpr hr) hb
    let H := r102TwoSlabJoinedRecord τ x (fun k : Fin p=>L k.val) (fun k : Fin q=>R k.val) (a,b)
    let u := r102FollowLabeledFlips x L
    let v := r102FollowLabeledFlips (u p) R
    let f := fun k=>r102WeightedSiteForce Ω g site (u k) amp0
    let f' := fun k=>r102WeightedSiteForce Ω g site (v k) amp1
    (∑' z : J→ℕ,⟪lp.single 2 z (1:ℝ),
      r102FrozenOscillatorWord hΩ U f' (fun k=>E (v k)) e
        (r102FrozenOscillatorWord hΩ U f (fun k=>E (u k)) d (lp.single 2 z (1:ℝ)) p) q⟫_ℝ) /
      originalCommonRingNormalizer Ω β =
      Real.exp (-(∫ t in Icc 0 β,E (spinPath H t))+
        r102SlabPhysicalPairAction β τ Ω g site amp0 amp1 H) := by
  intro d e H u v f f'
  have w := r102_fixed_labeled_two_slab_normalized_fold hΩ U site g amp0 amp1 E x L R d e p q
  dsimp only at w
  have ht : orderedClockSum (fun k=>(d k:ℝ)) p+orderedClockSum (fun k=>(e k:ℝ)) q=β := by
    rw [r102_positive_slab_clock_total hτ ha,r102_positive_slab_clock_total (sub_pos.mpr hr) hb]
    ring
  rw [ht] at w
  rw [r102_labeled_two_slab_static_energy hτ hr ha hb x L R E,
    r102_labeled_two_slab_pair_weight hτ hr ha hb x L R hΩ site g amp0 amp1]
  convert w using 2
  simp only [r102SlabClock]
  ring

end SK

#print axioms SK.r102_slab_periodic_mode_meas_bound
#print axioms SK.r102_labeled_two_slab_pair_weight
#print axioms SK.r102_original_labeled_word_trace_path

-- Source unit SKR102PhysicalClockDoubleScale

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK

open Lean in
macro "ratePScalePrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKR102OriginalRatePActionBridge 0) ++ `SK) ++ f.getId))

/-- The already verified original physical pushforward applied to a
general measurable two-pin test, including a nonstationary multiplier. -/
theorem r102_physical_clock_double_scale {β : ℝ} (hb : 0<β) (f : ℝ×ℝ→ℝ)
    (mf : Measurable f) :
    (∫ w,f w ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β)))) =
      β^2*(∫ w,f (β*w.1,β*w.2) ∂clock2) := by
  let T (t : ℝ) := β*t
  have mT : Measurable T := measurable_const.mul measurable_id
  have h : (∫ w,f (Prod.map T T w) ∂clock2) =
      (β⁻¹*β⁻¹)*(∫ w,f w ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β)))) := by
    rw [←integral_map (mT.prodMap mT).aemeasurable mf.aestronglyMeasurable,
      (ratePScalePrivate original_clock2_scale) β hb,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)]
  change _=β^2*(∫ w,f (Prod.map T T w) ∂clock2)
  rw [h]
  field_simp

end SK

#print axioms SK.r102_physical_clock_double_scale

-- Source unit SKR102OriginalReplicatedSlabMark

noncomputable section
open Set Filter Finset MeasureTheory Micro WardSpectral
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK

variable {I : Type*} [Fintype I]

def r102ReplicatedSlabRawMark (β τ : ℝ) (Ω g amp0 amp1 : I→ℝ) (w : ℝ×ℝ) : ℝ :=
  ∑ l,(β^2/2) * (r102SlabModeMultiplier τ amp0 amp1 l (β*w.1)*
    r102SlabModeMultiplier τ amp0 amp1 l (β*w.2)*
    (g l^2*SKFock.periodicOsc (Ω l) β (β*w.2-β*w.1)))

private theorem r102_source_mul (N : ℕ) (H : History N) (i : Fin N) (s t : ℝ) :
    PhysicalRenewal.Mehl.physicalSpinSign (spinPath H s i)*
      PhysicalRenewal.Mehl.physicalSpinSign (spinPath H t i)=spin H i s*spin H i t := by
  cases hs : spinPath H s i <;> cases ht : spinPath H t i <;>
    norm_num [PhysicalRenewal.Mehl.physicalSpinSign,spin,SK.s,hs,ht]

/-- The half-pair Green integral, after the actual physical-to-unit
clock Jacobian and the exact site sum, equals the model's literal
marked action. The representation premise merely identifies which
finite collection of oscillators realizes the specified L² function. -/
theorem r102_replicated_slab_pair_to_localMark {N : ℕ} (hN : 0<N)
    {β τ : ℝ} (hβ : 0<β) {Ω : I→ℝ} (hΩ : ∀ l,0<Ω l) (g amp0 amp1 : I→ℝ)
    {K : Kern} (hK : r102ReplicatedSlabRawMark β τ Ω g amp0 amp1 =ᵐ[clock2] K)
    (H : History N) :
    r102SlabPhysicalPairAction β τ (fun j : Fin N×I=>Ω j.2) (fun j=>g j.2)
      Prod.fst (fun j=>amp0 j.2) (fun j=>amp1 j.2) H = localMark β K H := by
  let A (j : Fin N×I) (t : ℝ) := r102SlabModePath τ (Prod.fst : Fin N×I→Fin N)
    (fun j=>amp0 j.2) (fun j=>amp1 j.2) H j t
  let F (j : Fin N×I) (w : ℝ×ℝ) :=
    A j w.1*A j w.2*(g j.2^2*SKFock.periodicOsc (Ω j.2) β (w.2-w.1))
  let C (l : I) := |amp0 l|+|amp1 l|
  have ma (j : Fin N×I) : Measurable (A j) := by
    have m : Measurable (fun t=>spinPath H t) := by simpa only [one_mul] using time_path H 1
    apply (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).mul
    exact (measurable_of_finite (fun x : Cube N=>PhysicalRenewal.Mehl.physicalSpinSign (x j.1))).comp m
  have aB (j : Fin N×I) (t : ℝ) : |A j t|≤C j.2 := by
    have a : |PhysicalRenewal.Mehl.physicalSpinSign (spinPath H t j.1)|=1 := by
      cases hj : spinPath H t j.1 <;> norm_num [PhysicalRenewal.Mehl.physicalSpinSign,hj]
    simp only [A,r102SlabModePath,abs_mul,a,mul_one,C,r102SlabModeMultiplier]
    split <;> (first | exact le_add_of_nonneg_right (abs_nonneg _) |
      exact le_add_of_nonneg_left (abs_nonneg _))
  have mF (j : Fin N×I) : Measurable (F j) := by
    exact (((ma j).comp measurable_fst).mul ((ma j).comp measurable_snd)).mul
      ((r102_slab_periodic_mode_meas_bound hβ (hΩ j.2) (g j.2)).1.comp
        (measurable_snd.sub measurable_fst))
  have FB (j : Fin N×I) (w : ℝ×ℝ) :
      |F j w|≤(C j.2*C j.2)*(g j.2^2*(2*(1+1/(Ω j.2*β)))) := by
    change |(A j w.1*A j w.2)*(g j.2^2*SKFock.periodicOsc (Ω j.2) β (w.2-w.1))|≤_
    rw [abs_mul (A j w.1*A j w.2),abs_mul (A j w.1) (A j w.2)]
    exact mul_le_mul
      (mul_le_mul (aB j w.1) (aB j w.2) (abs_nonneg _)
        ((abs_nonneg _).trans (aB j w.1)))
      ((r102_slab_periodic_mode_meas_bound hβ (hΩ j.2) (g j.2)).2 (w.2-w.1))
      (abs_nonneg _) (by dsimp [C]; positivity)
  let PF (j : Fin N×I) (w : ℝ×ℝ) := (β^2/2)*F j (β*w.1,β*w.2)
  have PFint (j : Fin N×I) : Integrable (PF j) clock2 := by
    apply Integrable.const_mul
    apply (integrable_const ((C j.2*C j.2)*(g j.2^2*(2*(1+1/(Ω j.2*β)))))).mono'
      (((mF j).comp ((measurable_const.mul measurable_fst).prodMk
        (measurable_const.mul measurable_snd))).aestronglyMeasurable)
    exact ae_of_all _ fun w=>by
      change ‖F j (β*w.1,β*w.2)‖≤_
      rw [Real.norm_eq_abs]
      exact FB j (β*w.1,β*w.2)
  have hact (j : Fin N×I) :
      (∫ w,F j w ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β))))/2 =
        ∫ w,PF j w ∂clock2 := by
    rw [r102_physical_clock_double_scale hβ (F j) (mF j)]
    unfold PF
    rw [integral_const_mul]
    ring
  have hPF (w : ℝ×ℝ) : (∑ j,PF j w)=
      (N:ℝ)*(r102ReplicatedSlabRawMark β τ Ω g amp0 amp1 w*crossQ β H H w) := by
    let s (i : Fin N) := spin H i (β*w.1)*spin H i (β*w.2)
    let k (l : I) := (β^2/2)*(r102SlabModeMultiplier τ amp0 amp1 l (β*w.1)*
      r102SlabModeMultiplier τ amp0 amp1 l (β*w.2)*
      (g l^2*SKFock.periodicOsc (Ω l) β (β*w.2-β*w.1)))
    have e (j : Fin N×I) : PF j w=s j.1*k j.2 := by
      change (β^2/2)*
        ((r102SlabModeMultiplier τ amp0 amp1 j.2 (β*w.1)*
          PhysicalRenewal.Mehl.physicalSpinSign (spinPath H (β*w.1) j.1))*
         (r102SlabModeMultiplier τ amp0 amp1 j.2 (β*w.2)*
          PhysicalRenewal.Mehl.physicalSpinSign (spinPath H (β*w.2) j.1))*
         (g j.2^2*SKFock.periodicOsc (Ω j.2) β (β*w.2-β*w.1)))=_
      calc
        _ = (PhysicalRenewal.Mehl.physicalSpinSign (spinPath H (β*w.1) j.1)*
          PhysicalRenewal.Mehl.physicalSpinSign (spinPath H (β*w.2) j.1))*k j.2 := by
          unfold k
          ring
        _ = _ := by rw [r102_source_mul]
    simp only [e,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul]
    change (∑ i,s i)*(∑ l,k l)=(N:ℝ)*((∑ l,k l)*((∑ i,s i)/(N:ℝ)))
    have hd : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp [hd]
  change (∑ j,(∫ w,F j w ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β))))/2)=_
  simp_rw [hact]
  rw [←integral_finsetSum _ (fun j _=>PFint j)]
  simp_rw [hPF]
  rw [integral_const_mul,localMark,test_repr]
  congr 1
  apply integral_congr_ae
  exact hK.mono (fun w hw=>congrArg (·*crossQ β H H w) hw)

end SK

#print axioms SK.r102_replicated_slab_pair_to_localMark

-- Source unit SKR102OriginalScalarWordSum

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators Classical
namespace SK
open PhysicalRenewal.Mehl

def r102ExtendTapeLabels {N d : ℕ} (hN : 0<N) (l : Fin d→Fin N)
    (i : ℕ) : Fin N := if e : i < d then l ⟨i,e⟩ else ⟨0,hN⟩

private theorem r102_extendTapeLabels_on {N d : ℕ} (hN : 0<N) (l : Fin d→Fin N) :
    (fun i : Fin d=>r102ExtendTapeLabels hN l i.val)=l := by
  funext i
  simp only [r102ExtendTapeLabels,dif_pos i.isLt]

/-- The original scalar occupation coefficient on two strictly ordered
time simplexes, zero elsewhere. Closure is not part of this individual
bath coefficient and is imposed separately by the original tape law. -/
def r102OriginalTwoSlabScalarWord {N p q : ℕ} (hN : 0<N)
    {J : Type*} [Fintype J] {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    {β τ : ℝ} (hτ : 0<τ) (hr : τ<β) (site : J→Fin N)
    (g amp0 amp1 : J→ℝ) (E : Cube N→ℝ)
    (x : Cube N) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (c : (Fin p→ℝ)×(Fin q→ℝ)) : ℝ :=
  if ha : c.1∈strictAbsoluteCalendar p τ then
    if hb : c.2∈strictAbsoluteCalendar q (β-τ) then
      let d := r102PositiveSlabGaps hτ ha
      let e := r102PositiveSlabGaps (sub_pos.mpr hr) hb
      let u := r102FollowLabeledFlips x (r102ExtendTapeLabels hN l)
      let v := r102FollowLabeledFlips (u p) (r102ExtendTapeLabels hN r)
      let f := fun k=>r102WeightedSiteForce Ω g site (u k) amp0
      let f' := fun k=>r102WeightedSiteForce Ω g site (v k) amp1
      ∑' z : J→ℕ,⟪lp.single 2 z (1:ℝ),r102FrozenOscillatorWord hΩ U f' (fun k=>E (v k)) e
        (r102FrozenOscillatorWord hΩ U f (fun k=>E (u k)) d (lp.single 2 z (1:ℝ)) p) q⟫_ℝ
    else 0
  else 0

variable {I : Type*} [Fintype I]

theorem r102_original_two_slab_word_weight {N p q : ℕ} (hN : 0<N)
    {β τ : ℝ} (hτ : 0<τ) (hr : τ<β) {Ω : I→ℝ} (hΩ : ∀ l,0<Ω l)
    (U : FiniteBathFock (Fin N×I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×I))
    (g amp0 amp1 : I→ℝ) {K : Kern} (hK : r102ReplicatedSlabRawMark β τ Ω g amp0 amp1 =ᵐ[clock2] K)
    (G : Sample N) (x : Cube N) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (c : (Fin p→ℝ)×(Fin q→ℝ)) (ha : c.1∈strictAbsoluteCalendar p τ)
    (hb : c.2∈strictAbsoluteCalendar q (β-τ)) :
    r102OriginalTwoSlabScalarWord hN (fun j : Fin N×I=>hΩ j.2) U hτ hr
      Prod.fst (fun j=>g j.2) (fun j=>amp0 j.2) (fun j=>amp1 j.2) (energy G) x l r c =
      originalCommonRingNormalizer (fun j : Fin N×I=>Ω j.2) β*
        pathWeight β 1 0 K G (r102TwoSlabJoinedRecord τ x l r c) := by
  have hβ : 0<β := hτ.trans hr
  let H := r102TwoSlabJoinedRecord τ x l r c
  let O := originalCommonRingNormalizer (fun j : Fin N×I=>Ω j.2) β
  have nO : 0<O := originalCommonRingNormalizer_pos (fun j : Fin N×I=>hΩ j.2) hβ
  have h := r102_original_labeled_word_trace_path hτ hr ha hb x
    (r102ExtendTapeLabels hN l) (r102ExtendTapeLabels hN r) (fun j : Fin N×I=>hΩ j.2)
    U Prod.fst (fun j=>g j.2) (fun j=>amp0 j.2) (fun j=>amp1 j.2) (energy G)
  dsimp only at h
  rw [r102_extendTapeLabels_on hN l,r102_extendTapeLabels_on hN r] at h
  rw [r102_replicated_slab_pair_to_localMark hN hβ hΩ g amp0 amp1 hK] at h
  simp_rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hβ.le,←action_clock hβ] at h
  have hW : Real.exp (Gaction β G H+localMark β K H)=pathWeight β 1 0 K G H := by
    simp [localMark,pathWeight,markTerm]
  rw [hW] at h
  unfold r102OriginalTwoSlabScalarWord
  rw [dif_pos ha,dif_pos hb]
  have hh := (div_eq_iff nO.ne').mp h
  exact hh.trans (mul_comm _ _)

def r102CommonSlabSpinBathZfree {N : ℕ} (Γ β : ℝ) (Ω : I→ℝ) : ℝ :=
  partition (basis (0 : Cube N→ℝ) Γ) β *
    originalCommonRingNormalizer (fun j : Fin N×I=>Ω j.2) β

/-- The explicit scalar summation over initial spins, count pairs,
words, and their original product simplexes, with exact closure. -/
def r102ClosedTwoSlabScalarSum {N : ℕ} (Γ β τ : ℝ)
    (W : ∀ p q, Cube N→(Fin p→Fin N)→(Fin q→Fin N)→
      ((Fin p→ℝ)×(Fin q→ℝ))→ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : Cube N,∑' w : ℕ×ℕ,(ENNReal.ofReal (Γ^w.1)*ENNReal.ofReal (Γ^w.2)) *
    ∑ l : Fin w.1→Fin N,∑ r : Fin w.2→Fin N,
      ∫⁻ c, (if (∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)) then
        W w.1 w.2 x l r c else 0) ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ

theorem r102_scalar_cut_of_ae {N : ℕ} {Γ β τ : ℝ}
    (hΓ : 0≤Γ) (hτ : 0≤τ) (hr : τ≤β) (F : History N→ℝ≥0∞) (mF : Measurable F)
    (W : ∀ p q, Cube N→(Fin p→Fin N)→(Fin q→Fin N)→
      ((Fin p→ℝ)×(Fin q→ℝ))→ℝ≥0∞)
    (agree : ∀ p q x l r, ∀ᵐ c ∂r102TwoSlabAbsoluteMeasure p q β τ,
      F (r102TwoSlabJoinedRecord τ x l r c)=W p q x l r c) :
    (∫⁻ H,F H ∂freeLoops N Γ β)=
      ENNReal.ofReal ((partition (basis (0 : Cube N→ℝ) Γ) β)⁻¹)*
        r102ClosedTwoSlabScalarSum Γ β τ W := by
  rw [r102_original_freeLoops_twoSlab_lintegral Γ β τ hΓ hτ hr F mF,
    r102ClosedTwoSlabScalarSum]
  congr 1
  apply tsum_congr
  intro x
  apply tsum_congr
  intro w
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  apply lintegral_congr_ae
  filter_upwards [agree w.1 w.2 x l r] with c hc
  rw [hc]

/-- A term of the unnormalized original occupation-word sum, on the
known support of its two actual simplexes. -/
def r102ReplicatedOriginalTwoSlabWord {N : ℕ} (hN : 0<N)
    {β τ : ℝ} (hτ : 0<τ) (hr : τ<β)
    {Ω : I→ℝ} (hΩ : ∀ l,0<Ω l)
    (U : FiniteBathFock (Fin N×I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×I))
    (g amp0 amp1 : I→ℝ) (G : Sample N) (p q : ℕ)
    (x : Cube N) (l : Fin p→Fin N) (r : Fin q→Fin N) (c : (Fin p→ℝ)×(Fin q→ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (r102OriginalTwoSlabScalarWord hN (fun j : Fin N×I=>hΩ j.2) U hτ hr
    Prod.fst (fun j=>g j.2) (fun j=>amp0 j.2) (fun j=>amp1 j.2) (energy G) x l r c)

theorem r102_scalar_product_calendar_ae {p q : ℕ} (β τ : ℝ) :
    ∀ᵐ c ∂r102TwoSlabAbsoluteMeasure p q β τ,
      c.1∈strictAbsoluteCalendar p τ ∧ c.2∈strictAbsoluteCalendar q (β-τ) := by
  have mm : MeasurableSet (strictAbsoluteCalendar p τ ×ˢ strictAbsoluteCalendar q (β-τ)) :=
    (strictAbsoluteCalendar_measurable p τ).prod (strictAbsoluteCalendar_measurable q (β-τ))
  exact (Measure.ae_prod_mem_iff_ae_ae_mem mm).mpr (by
    filter_upwards [ae_restrict_mem (μ:=volume) (strictAbsoluteCalendar_measurable p τ)] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) (strictAbsoluteCalendar_measurable q (β-τ))] with b hb
    exact ⟨ha,hb⟩)


end SK

#print axioms SK.r102_scalar_cut_of_ae
#print axioms SK.r102_original_two_slab_word_weight

-- Source unit SKR102OriginalSlabMarkCalibration

noncomputable section
open Set Filter Finset MeasureTheory Micro WardSpectral
open scoped ENNReal InnerProductSpace lp BigOperators Classical
namespace SK
open PhysicalRenewal.Mehl

variable {I : Type*} [Fintype I]

def r102SlabCalibratedFrequency (w : ℝ) (W : I→ℝ) : Option I→ℝ
  | none=>w
  | some i=>W i

def r102SlabCalibratedCoupling (β a w : ℝ) (A W : I→ℝ) : Option I→ℝ
  | none=>r102ProbeCoupling β a w
  | some i=>r102ProbeCoupling β (A i) (W i)

def r102SlabCalibratedMultiplier (b ε : ℝ) (i : Fin 2) : Option I→ℝ
  | none=>1+ε*r102IntervalSlabValues 0 b i
  | some _=>1

private theorem r102_calibrated_mode_lag (β a w t : ℝ) (hβ : 0<β) :
    r102ProbeCoupling β a w ^ 2*SKFock.periodicOsc w β (-t)=r102ProbeBath β a w t := by
  rw [SKFock.periodicOsc_even w β hβ]
  simp [r102ProbeBath,originalFoldedBath]

omit [Fintype I] in
private theorem r102_calibrated_interval_multiplier {β b : ℝ} (hβ : 0<β)
    (ε : ℝ) {t : ℝ} (ht : 0<t) :
    r102SlabModeMultiplier (β*b) (r102SlabCalibratedMultiplier (I:=I) b ε 0)
      (r102SlabCalibratedMultiplier b ε 1) none (β*t)=
      1+ε*r102IntervalModulation 0 b t := by
  have ee : β*t≤β*b ↔ t≤b := mul_le_mul_iff_right₀ hβ
  by_cases he : t≤b
  · simp [r102SlabModeMultiplier,r102SlabCalibratedMultiplier,r102IntervalSlabValues,
      r102IntervalModulation,ee,he,ht]
  · simp [r102SlabModeMultiplier,r102SlabCalibratedMultiplier,r102IntervalSlabValues,
      r102IntervalModulation,ee,he,ht]

/-- Exact positive finite oscillator realization of the interval
mark, with the distinguished mode's two independently frozen slab
multipliers and every generic positive auxiliary mode left static. -/
theorem r102_finite_static_auxiliaries_two_slab_mark
    {β a w : ℝ} (hβ : 0<β) (ha : 0<a) (hw : 0<w)
    (b ε : ℝ) (A W : I→ℝ) (hA : ∀i,0<A i) (hW : ∀i,0<W i) :
    r102ReplicatedSlabRawMark β (β*b) (r102SlabCalibratedFrequency w W)
      (r102SlabCalibratedCoupling β a w A W) (r102SlabCalibratedMultiplier b ε 0)
      (r102SlabCalibratedMultiplier b ε 1) =ᵐ[clock2]
      ((∑ i,A i • probeMark hβ (W i))+
        r102OscModMark hβ a w ε (r102IntervalModulation 0 b)
          (r102_interval_modulation_tame 0 b) : Kern) := by
  let O := r102OscModMark hβ a w ε (r102IntervalModulation 0 b)
    (r102_interval_modulation_tame 0 b)
  let S (i : I) := A i • probeMark hβ (W i)
  have eClk : ∀ᵐ x ∂clock2,x.1∈Ioc (0:ℝ) 1 ∧ x.2∈Ioc (0:ℝ) 1 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mpr (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y hy
      exact ⟨hx,hy⟩)
  have sA (i : I) := r102_physical_probe_mark_ae hβ (hA i) (hW i)
  filter_upwards [eClk,Filter.eventually_all.mpr sA,
    r102_original_modulated_probe_mark_ae hβ ha hw ε _ (r102_interval_modulation_tame 0 b),
    Lp.coeFn_finsetSum (Finset.univ : Finset I) S,Lp.coeFn_add (∑ i,S i) O] with v hv vA vO vs va
  unfold r102ReplicatedSlabRawMark
  rw [Fintype.sum_option]
  change _=((∑ i,S i)+O : Kern) v
  rw [va]
  change _=(∑ i,S i) v+O v
  rw [vs]
  simp only [Finset.sum_apply]
  have em (i : I) (t : ℝ) :
      r102SlabModeMultiplier (β*b) (r102SlabCalibratedMultiplier b ε 0)
        (r102SlabCalibratedMultiplier b ε 1) (some i) t=1 := by
    simp [r102SlabModeMultiplier,r102SlabCalibratedMultiplier]
  simp_rw [em,one_mul,r102SlabCalibratedFrequency,r102SlabCalibratedCoupling,
    show β*v.2-β*v.1=-(β*v.1-β*v.2) by ring,r102_calibrated_mode_lag _ _ _ _ hβ]
  rw [r102_calibrated_interval_multiplier hβ ε hv.1.1,
      r102_calibrated_interval_multiplier hβ ε hv.2.1]
  have Aeq : ∑ i : I,β^2/2 * r102ProbeBath β (A i) (W i) (β*v.1-β*v.2) =
        ∑ i,S i v := Finset.sum_congr rfl fun i _ =>vA i
  rw [Aeq,show O v=_ from vO]
  unfold r102RawModulatedProbe
  ring

end SK

#print axioms SK.r102_finite_static_auxiliaries_two_slab_mark
