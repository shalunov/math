module

public import SKFockMehlerFoldedMatch
public import SKOriginalMarkedSpinPath
public import SKFockCutoffPeriodization
public import SKOriginalCommonRingGaussian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section


-- SOURCE SEGMENT SKExactFoldedPhysicalCalendar


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Actual elapsed left endpoint of a calendar cell on the circle rooted
at its first endpoint. -/
def ringCellStart {n : ℕ} (d : Fin (n+1)→ℝ) (i : Fin (n+1)) : ℝ :=
  actualRootedTime d 0 i

theorem actual_root_is_lifted_start_difference {n : ℕ} (d : Fin (n+1)→ℝ)
    (i j : Fin (n+1)) :
    actualRootedTime d i j=ringCellStart d j-ringCellStart d i+
      (if i.val≤j.val then 0 else ∑ r,d r) := by
  unfold ringCellStart actualRootedTime
  simp only [Fin.val_zero, Nat.zero_le, if_true]
  split_ifs <;> ring

/-- The exact finite-bath common circle block, specified with its actual
time differences rather than with any particular seam. The equality case
uses the same order of the two one-dimensional integrations as the source
Mehler Green block. -/
def commonRingCellBlock {n : ℕ} (K : ℝ→ℝ) (d : Fin (n+1)→ℝ)
    (i j : Fin (n+1)) : ℝ :=
  if i=j then
    ∫ v in 0..d i,∫ u in 0..d i,K (u-v)
  else
    ∫ u in 0..d i,∫ v in 0..d j,K (ringCellStart d j+v-(ringCellStart d i+u))

theorem actual_folded_calendar_block {n : ℕ} {Ω : ℝ} (hΩ : 0<Ω) (g : ℝ)
    (d : Fin (n+1)→ℝ) (hd : ∀ i,0<d i) (i j : Fin (n+1)) :
    (2*Ω*g^2)*actualContinuousGreenBlock Ω d i j =
      commonRingCellBlock (fun t => g^2*SKFock.periodicOsc Ω (∑ r,d r) t) d i j := by
  let β := ∑ r,d r
  have hβ : 0<β := Finset.sum_pos (fun r _ => hd r) Finset.univ_nonempty
  have hdi : d i≤β :=
    Finset.single_le_sum (s:=Finset.univ) (fun r _ => (hd r).le) (Finset.mem_univ i)
  by_cases hij : i=j
  · rw [actualContinuousGreenBlock,commonRingCellBlock,if_pos hij,if_pos hij]
    simp_rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc 0 (d i) := by
      simpa only [Set.uIcc_of_le (hd i).le] using hv
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc 0 (d i) := by
      simpa only [Set.uIcc_of_le (hd i).le] using hu
    have harg : |u-v|∈Icc 0 β :=
      ⟨abs_nonneg _,(abs_le.mpr ⟨by linarith only [hu'.1,hv'.2],
         by linarith only [hu'.2,hv'.1]⟩ : |u-v|≤d i).trans hdi⟩
    change (2*Ω*g^2)*loopGreen Ω β |u-v|=g^2*SKFock.periodicOsc Ω β (u-v)
    rw [SKFock.actual_mehler_folded_on_clock hΩ hβ _ g harg]
    by_cases hh : 0≤u-v
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg (lt_of_not_ge hh),SKFock.periodicOsc_even Ω β hβ]
  · rw [actualContinuousGreenBlock,commonRingCellBlock,if_neg hij,if_neg hij]
    simp_rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc 0 (d i) := by
      simpa only [Set.uIcc_of_le (hd i).le] using hu
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc 0 (d j) := by
      simpa only [Set.uIcc_of_le (hd j).le] using hv
    have harg := actual_disjoint_continuous_root_lift d (fun r => (hd r).le) hij hu' hv'
    change (2*Ω*g^2)*loopGreen Ω β (actualRootedTime d i j+v-u)=
      g^2*SKFock.periodicOsc Ω β (ringCellStart d j+v-(ringCellStart d i+u))
    rw [SKFock.actual_mehler_folded_on_clock hΩ hβ _ g harg,
      actual_root_is_lifted_start_difference]
    by_cases hh : i.val≤j.val
    · rw [if_pos hh]
      congr 2
      ring
    · rw [if_neg hh]
      have hcalc : ringCellStart d j-ringCellStart d i+β+v-u=
          (ringCellStart d j+v-(ringCellStart d i+u))+β := by ring
      rw [hcalc,SKFock.periodicOsc_period Ω β hβ]

/-- Original physical oscillator drive multiplied at two source times,
with the precise squared zero-point coordinate conversion. -/
theorem physical_force_product {J : Type*} [Fintype J]
    {Ω : J→ℝ} (hΩ : ∀ l,0<Ω l) (g : J→ℝ) (i j : Bool) (l : J) :
    physicalSpinForce Ω g i l*physicalSpinForce Ω g j l =
      (physicalSpinSign i*physicalSpinSign j)*(2*Ω l*g l^2) := by
  unfold physicalSpinForce
  have h : Real.sqrt (2*Ω l)^2=2*Ω l := Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ l).le)
  calc
    _ = (physicalSpinSign i*physicalSpinSign j)*(g l^2*Real.sqrt (2*Ω l)^2) := by ring
    _ = _ := by rw [h]; ring

#print axioms actual_root_is_lifted_start_difference
#print axioms actual_folded_calendar_block
#print axioms physical_force_product

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalFiniteBathPeriodization


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

/-- Bare time kernel of precisely the finite modes in the original
Hamiltonian, with no artificial order, spectral trimming, or extra factor
of two. -/
def originalBareTime (Ω g : J→ℝ) (t : ℝ) : ℝ :=
  ∑ l,g l^2*Transfer.free (Ω l) t

def originalFoldedBath (Ω g : J→ℝ) (β t : ℝ) : ℝ :=
  ∑ l,g l^2*SKFock.periodicOsc (Ω l) β t

theorem original_bare_time_integrable {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) (g : J→ℝ) :
    Integrable (originalBareTime Ω g) := by
  apply integrable_finsetSum
  intro l _
  exact ((Transfer.free_integral _ (hΩ l)).1).const_mul _

theorem original_bare_time_continuous (Ω g : J→ℝ) : Continuous (originalBareTime Ω g) := by
  unfold originalBareTime
  apply continuous_finsetSum
  intro l _
  unfold Transfer.free
  fun_prop

theorem original_bare_time_even (Ω g : J→ℝ) : Function.Even (originalBareTime Ω g) := by
  intro t
  unfold originalBareTime
  apply Finset.sum_congr rfl
  intro l _
  simp [Transfer.free]

theorem original_bare_time_nonneg (Ω g : J→ℝ) (t : ℝ) : 0≤originalBareTime Ω g t := by
  unfold originalBareTime
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem original_bare_time_antitone {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) (g : J→ℝ) :
    AntitoneOn (originalBareTime Ω g) (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  apply Finset.sum_le_sum
  intro l _
  unfold Transfer.free
  have hx' : 0≤x := hx
  have hy' : 0≤y := hy
  rw [abs_of_nonneg hy',abs_of_nonneg hx']
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (hΩ l).le))) (sq_nonneg _)

/-- The actual common normalized circle uses the physical winding
periodization of its bare time kernel, not a new guessed finite-period bath. -/
theorem periodized_original_bare_time {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) (g : J→ℝ)
    {β : ℝ} (hβ : 0<β) :
    SKCold.Winding.periodizedBath β (originalBareTime Ω g)=originalFoldedBath Ω g β := by
  funext t
  unfold SKCold.Winding.periodizedBath originalBareTime originalFoldedBath
  rw [Summable.tsum_finsetSum (fun l _ =>
    (SKFock.exponential_winding_summable (hΩ l) hβ t).mul_left (g l^2))]
  apply Finset.sum_congr rfl
  intro l _
  rw [tsum_mul_left]
  exact congrArg (fun x => g l^2*x) (SKFock.periodized_exponential_exact (hΩ l) hβ t)

#print axioms periodized_original_bare_time

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKPhysicalModesCommonRingAction


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

theorem original_foldedBath_continuous {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    Continuous (originalFoldedBath Ω g β) := by
  rw [←periodized_original_bare_time hΩ g hβ]
  exact SKCold.Winding.periodizedBath_continuous hβ (original_bare_time_continuous Ω g)
    (original_bare_time_integrable hΩ g) (original_bare_time_even Ω g)
    (original_bare_time_nonneg Ω g) (original_bare_time_antitone hΩ g)

private theorem periodicMode_continuous {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) :
    Continuous (SKFock.periodicOsc Ω β) := by
  have h := original_foldedBath_continuous (J:=Unit) (Ω:=fun _=>Ω) (fun _ => hΩ) (fun _=>1) hβ
  have heq : originalFoldedBath (fun _ : Unit=>Ω) (fun _=>1) β=SKFock.periodicOsc Ω β := by
    funext t
    simp [originalFoldedBath]
  rwa [heq] at h

private theorem interval_double_sum {L : Type*} (I : Finset L)
    (F : L→ℝ→ℝ→ℝ) (hF : ∀ l∈I,Continuous (Function.uncurry (F l)))
    (a b c d : ℝ) :
    (∫ x in a..b,∫ y in c..d,∑ l∈I,F l x y) =
      ∑ l∈I,∫ x in a..b,∫ y in c..d,F l x y := by
  have hi (x : ℝ) :
      (∫ y in c..d,∑ l∈I,F l x y)=∑ l∈I,∫ y in c..d,F l x y := by
    apply intervalIntegral.integral_finsetSum
    intro l hl
    exact ((hF l hl).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [hi]
  apply intervalIntegral.integral_finsetSum
  intro l hl
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (hF l hl) continuous_const).intervalIntegrable _ _

theorem commonRingCellBlock_sum {L : Type*} {n : ℕ} (I : Finset L) (K : L→ℝ→ℝ)
    (hK : ∀ l∈I,Continuous (K l)) (d : Fin (n+1)→ℝ) (i j : Fin (n+1)) :
    commonRingCellBlock (fun t => ∑ l∈I,K l t) d i j=
      ∑ l∈I,commonRingCellBlock (K l) d i j := by
  by_cases hij : i=j
  · simp only [commonRingCellBlock,if_pos hij]
    exact interval_double_sum I (fun l v u=>K l (u-v))
      (fun l hl=> (hK l hl).comp (continuous_snd.sub continuous_fst)) _ _ _ _
  · simp only [commonRingCellBlock,if_neg hij]
    exact interval_double_sum I (fun l u v=>K l (ringCellStart d j+v-(ringCellStart d i+u)))
      (fun l hl=> (hK l hl).comp
        ((continuous_const.add continuous_snd).sub (continuous_const.add continuous_fst))) _ _ _ _

/-- The exact physical force action is the one common circle action for
the same spin history, using the bare bath winding periodization. -/
theorem physical_modes_action_is_common_ring {n : ℕ} {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (g : J→ℝ) (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) (s : Fin (n+1)→Bool) :
    let β := ∑ i,d i
    physicalModesCalendarAction Ω g d s =
      (∑ i,∑ j,physicalSpinSign (s i)*physicalSpinSign (s j)*
        commonRingCellBlock (SKCold.Winding.periodizedBath β (originalBareTime Ω g)) d i j)/2 := by
  intro β
  have hβ : 0<β := Finset.sum_pos (fun i _=>hd i) Finset.univ_nonempty
  have hB (i j : Fin (n+1)) :
      commonRingCellBlock (SKCold.Winding.periodizedBath β (originalBareTime Ω g)) d i j =
        ∑ l,commonRingCellBlock (fun t=>g l^2*SKFock.periodicOsc (Ω l) β t) d i j := by
    rw [periodized_original_bare_time hΩ g hβ]
    exact commonRingCellBlock_sum Finset.univ _ (fun l _ =>
      continuous_const.mul (periodicMode_continuous (hΩ l) hβ)) d i j
  have hterm (l : J) (i j : Fin (n+1)) :
      physicalSpinForce Ω g (s i) l*physicalSpinForce Ω g (s j) l*
        actualContinuousGreenBlock (Ω l) d i j =
      (physicalSpinSign (s i)*physicalSpinSign (s j))*
        commonRingCellBlock (fun t=>g l^2*SKFock.periodicOsc (Ω l) β t) d i j := by
    rw [physical_force_product hΩ g,mul_assoc (physicalSpinSign (s i)*physicalSpinSign (s j)),
      actual_folded_calendar_block (hΩ l) (g l) d hd i j]
  unfold physicalModesCalendarAction
  simp_rw [hterm,hB]
  rw [←Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

#print axioms physical_modes_action_is_common_ring

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualOrderedAbsoluteSimplex


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Literal elapsed time gaps from a list of absolute jump times. The
recursion appends the final physical residual exactly as the checked
Dyson integral does. -/
def absoluteCalendarGaps : (n : ℕ)→ℝ→(Fin n→ℝ)→(Fin (n+1)→ℝ)
  | 0, β, _ => fun _ => β
  | n+1, β, a => Fin.snoc
    (absoluteCalendarGaps n (a (Fin.last n)) (Fin.init a)) (β-a (Fin.last n))

/-- Strictly ordered internal times on one clock. Boundary times are
dropped only by a null-set theorem, not assumed away in a time average. -/
def strictAbsoluteCalendar : (n : ℕ)→ℝ→Set (Fin n→ℝ)
  | 0, _ => univ
  | n+1, β => {a | a (Fin.last n)∈Ioo 0 β ∧ Fin.init a∈strictAbsoluteCalendar n (a (Fin.last n))}

theorem absoluteCalendarGaps_continuous (n : ℕ) :
    Continuous (fun p : ℝ×(Fin n→ℝ) => absoluteCalendarGaps n p.1 p.2) := by
  induction n with
  | zero => exact continuous_pi (fun _ => continuous_fst)
  | succ n hn =>
    have hlast : Continuous (fun p : ℝ×(Fin (n+1)→ℝ) => p.2 (Fin.last n)) :=
      (continuous_apply _).comp continuous_snd
    have hinit : Continuous (fun p : ℝ×(Fin (n+1)→ℝ) => Fin.init p.2) :=
      continuous_pi (fun i => (continuous_apply i.castSucc).comp continuous_snd)
    change Continuous (fun p : ℝ×(Fin (n+1)→ℝ) => @Fin.snoc (n+1) (fun _ => ℝ)
      (absoluteCalendarGaps n (p.2 (Fin.last n)) (Fin.init p.2)) (p.1-p.2 (Fin.last n)))
    exact continuous_append_gap (hn.comp (hlast.prodMk hinit)) (continuous_fst.sub hlast)

private theorem strictAbsoluteCalendar_joint_measurable (n : ℕ) :
    MeasurableSet {p : ℝ×(Fin n→ℝ) | p.2∈strictAbsoluteCalendar n p.1} := by
  induction n with
  | zero => simp [strictAbsoluteCalendar]
  | succ n hn =>
    let A (p : ℝ×(Fin (n+1)→ℝ)) := p.2 (Fin.last n)
    let B (p : ℝ×(Fin (n+1)→ℝ)) := Fin.init p.2
    have hA : Measurable A := (measurable_pi_apply _).comp measurable_snd
    have hB : Measurable B := Measurable.of_eval (fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_snd)
    change MeasurableSet ({p : ℝ×(Fin (n+1)→ℝ) | 0<A p} ∩
      {p | A p<p.1} ∩ (fun p => (A p,B p)) ⁻¹' {q : ℝ×(Fin n→ℝ) | q.2∈strictAbsoluteCalendar n q.1})
    exact ((measurableSet_lt measurable_const hA).inter
      (measurableSet_lt hA measurable_fst)).inter ((hA.prodMk hB) hn)

theorem strictAbsoluteCalendar_measurable (n : ℕ) (β : ℝ) :
    MeasurableSet (strictAbsoluteCalendar n β) := by
  let H (a : Fin n→ℝ) := (β,a)
  have hm : Measurable H := measurable_const.prodMk measurable_id
  exact hm (strictAbsoluteCalendar_joint_measurable n)

theorem strictAbsoluteCalendar_mem_closed_box (n : ℕ) {β : ℝ} {a : Fin n→ℝ}
    (ha : a∈strictAbsoluteCalendar n β) :
    a∈Icc (fun _=>0) (fun _=>β) := by
  induction n generalizing β with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n hn =>
    rcases ha with ⟨hL,hP⟩
    have hF := hn hP
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hL.1.le
      · exact hF.1 j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hL.2.le
      · exact (hF.2 j).trans hL.2.le

private theorem strictAbsoluteCalendar_integrable (n : ℕ) (β : ℝ)
    {f : (Fin (n+1)→ℝ)→ℝ} (hf : Continuous f) :
    Integrable ((strictAbsoluteCalendar n β).indicator
      (fun a => f (absoluteCalendarGaps n β a))) := by
  have hG : Continuous (fun a => f (absoluteCalendarGaps n β a)) :=
    hf.comp ((absoluteCalendarGaps_continuous n).comp (continuous_const.prodMk continuous_id))
  apply (integrable_indicator_iff (strictAbsoluteCalendar_measurable n β)).mpr
  exact (hG.continuousOn.integrableOn_compact
    (isCompact_Icc (a := (fun _ : Fin n => (0:ℝ))) (b := (fun _ : Fin n => β)))).mono_set
      (fun _ ha => strictAbsoluteCalendar_mem_closed_box n ha)

/-- Exact bridge from the checked nested physical gap integral to
ordinary product Lebesgue integration on the genuine ordered absolute
jump times. This is the measure on which finite parity cuts can act. -/
theorem gapCalendarIntegral_eq_absolute_simplex (n : ℕ) {β : ℝ} (hβ : 0≤β)
    {f : (Fin (n+1)→ℝ)→ℝ} (hf : Continuous f) :
    gapCalendarIntegral n β f =
      ∫ a in strictAbsoluteCalendar n β, f (absoluteCalendarGaps n β a) := by
  induction n generalizing β with
  | zero =>
    have hV : (volume : Measure (Fin 0→ℝ)).real Set.univ=1 := by
      rw [measureReal_def,volume_pi,Measure.pi_empty_univ,ENNReal.toReal_one]
    simp [gapCalendarIntegral,strictAbsoluteCalendar,absoluteCalendarGaps,hV]
  | succ n hn =>
    let Q (a : Fin (n+1)→ℝ) := (strictAbsoluteCalendar (n+1) β).indicator
      (fun a => f (absoluteCalendarGaps (n+1) β a)) a
    have hQ : Integrable Q := strictAbsoluteCalendar_integrable (n+1) β hf
    rw [←integral_indicator (strictAbsoluteCalendar_measurable (n+1) β)]
    change (∫ s in 0..β,gapCalendarIntegral n s
      (fun d=>f (Fin.snoc d (β-s))))=∫ a,Q a
    rw [physical_integral_fin_snoc Q hQ]
    have hfun (s : ℝ) :
        (∫ a : Fin n→ℝ,Q (Fin.snoc a s)) =
          (Ioo 0 β).indicator (fun s=>gapCalendarIntegral n s
            (fun d=>f (Fin.snoc d (β-s)))) s := by
      by_cases hs : s∈Ioo 0 β
      · rw [Set.indicator_of_mem hs]
        have h (a : Fin n→ℝ) : Q (Fin.snoc a s)=
            (strictAbsoluteCalendar n s).indicator
              (fun a=>f (Fin.snoc (absoluteCalendarGaps n s a) (β-s))) a := by
          by_cases ha : a∈strictAbsoluteCalendar n s
          · have hmem : Fin.snoc a s∈strictAbsoluteCalendar (n+1) β := by
              change (@Fin.snoc n (fun _=>ℝ) a s) (Fin.last n)∈Ioo 0 β ∧
                Fin.init (@Fin.snoc n (fun _=>ℝ) a s)∈strictAbsoluteCalendar n
                  ((@Fin.snoc n (fun _=>ℝ) a s) (Fin.last n))
              rw [Fin.snoc_last,Fin.init_snoc]
              exact ⟨hs,ha⟩
            dsimp only [Q]
            rw [Set.indicator_of_mem hmem,Set.indicator_of_mem ha]
            simp [absoluteCalendarGaps]
          · have hnot : Fin.snoc a s∉strictAbsoluteCalendar (n+1) β := by
              intro hmem
              exact ha (by simpa using hmem.2)
            dsimp only [Q]
            rw [Set.indicator_of_notMem hnot,Set.indicator_of_notMem ha]
        simp_rw [h]
        rw [integral_indicator (strictAbsoluteCalendar_measurable n s)]
        exact (hn hs.1.le (hf.comp (continuous_append_gap continuous_id continuous_const))).symm
      · rw [Set.indicator_of_notMem hs]
        have h (a : Fin n→ℝ) : Q (Fin.snoc a s)=0 := by
          have hnot : Fin.snoc a s∉strictAbsoluteCalendar (n+1) β := by
            intro ha
            exact hs (by simpa using ha.1)
          exact Set.indicator_of_notMem hnot _
        simp_rw [h,integral_zero]
    simp_rw [hfun]
    rw [integral_indicator measurableSet_Ioo,intervalIntegral.integral_of_le hβ,
      integral_Ioc_eq_integral_Ioo]


private theorem exact_gap_integral_one (n : ℕ) (β : ℝ) :
    gapCalendarIntegral n β (fun _=>1)=orderedVolume n β := by
  induction n generalizing β with
  | zero => rfl
  | succ n hn => simp only [gapCalendarIntegral,orderedVolume,hn]

/-- The genuine ordered-product clock has just the exact factorial
volume used by the original operator-Dyson series. -/
theorem strict_absolute_calendar_factorial (n : ℕ) {β : ℝ} (hβ : 0≤β) :
    (volume : Measure (Fin n→ℝ)).real (strictAbsoluteCalendar n β)=β^n/(n.factorial:ℝ) := by
  have h := gapCalendarIntegral_eq_absolute_simplex n hβ
    (f:=fun _ => 1) continuous_const
  simpa [exact_gap_integral_one,orderedVolume_factorial,setIntegral_const] using h.symm

/-- A measurement cut cannot carry a jump-time atom under any of these
finite-dimensional ordered physical calendars. -/
theorem absolute_jump_plane_null {n : ℕ} (i : Fin n) (t : ℝ) :
    (volume : Measure (Fin n→ℝ)) {a | a i=t}=0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i t

theorem strict_absolute_calendar_cut_null {n : ℕ} (i : Fin n) (t β : ℝ) :
    ((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)) {a | a i=t}=0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (absolute_jump_plane_null i t)) bot_le

#print axioms gapCalendarIntegral_eq_absolute_simplex
#print axioms strict_absolute_calendar_factorial
#print axioms strict_absolute_calendar_cut_null

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKAbsoluteSimplexFiniteCut


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- The recursively integrated absolute calendar is exactly the
increasing list in the open physical time interval. -/
theorem strictAbsoluteCalendar_iff (n : ℕ) (β : ℝ) (a : Fin n→ℝ) :
    a∈strictAbsoluteCalendar n β ↔ (∀i,a i∈Ioo 0 β) ∧ StrictMono a := by
  induction n generalizing β with
  | zero =>
    constructor
    · intro _
      exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · intro _
      exact mem_univ _
  | succ n hn =>
    constructor
    · rintro ⟨hL,hP⟩
      obtain ⟨hR,hS⟩ := (hn (a (Fin.last n)) (Fin.init a)).mp hP
      constructor
      · intro i
        refine Fin.lastCases hL (fun j => ?_) i
        exact ⟨(hR j).1,(hR j).2.trans hL.2⟩
      · intro i j
        refine Fin.lastCases (motive:=fun j => i<j→a i<a j) ?_ (fun k=>?_) j
        · refine Fin.lastCases (motive:=fun i=>i<Fin.last n→a i<a (Fin.last n)) ?_
            (fun l _ => (hR l).2) i
          exact fun h=>False.elim (lt_irrefl _ h)
        · refine Fin.lastCases (motive:=fun i=>i<k.castSucc→a i<a k.castSucc) ?_
            (fun l hl=>hS (Fin.castSucc_lt_castSucc_iff.mp hl)) i
          exact fun h=>False.elim (not_lt_of_ge (Fin.le_last _) h)
    · rintro ⟨hR,hS⟩
      refine ⟨hR _,(hn (a (Fin.last n)) (Fin.init a)).mpr ⟨?_,?_⟩⟩
      · intro i
        exact ⟨(hR i.castSucc).1,hS (Fin.castSucc_lt_last _)⟩
      · intro i j h
        exact hS (Fin.castSucc_lt_castSucc_iff.mpr h)

/-- Separating the first p absolute jump times from the next q jump
times is a genuine product-Lebesgue change of variables. -/
def appendAbsoluteClock (p q : ℕ) :
    ((Fin p→ℝ)×(Fin q→ℝ)) ≃ᵐ (Fin (p+q)→ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p⊕Fin q => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p+q) => ℝ) finSumFinEquiv)

theorem appendAbsoluteClock_preserving (p q : ℕ) :
    MeasurePreserving (appendAbsoluteClock p q)
      ((volume : Measure (Fin p→ℝ)).prod (volume : Measure (Fin q→ℝ))) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (p+q) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p⊕Fin q => ℝ))

theorem appendAbsoluteClock_start {p q : ℕ} (x : Fin p→ℝ) (y : Fin q→ℝ) (i : Fin p) :
    appendAbsoluteClock p q (x,y) (i.castAdd q)=x i := by
  simp only [appendAbsoluteClock,MeasurableEquiv.trans_apply,MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rw [←finSumFinEquiv_apply_left,Equiv.piCongrLeft_apply_apply]
  rfl

theorem appendAbsoluteClock_tail {p q : ℕ} (x : Fin p→ℝ) (y : Fin q→ℝ) (i : Fin q) :
    appendAbsoluteClock p q (x,y) (i.natAdd p)=y i := by
  simp only [appendAbsoluteClock,MeasurableEquiv.trans_apply,MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rw [←finSumFinEquiv_apply_right,Equiv.piCongrLeft_apply_apply]
  rfl

/-- The physical slice counts p jumps before the measurement and q
after. The strict inequalities omit only the proved null cut planes. -/
def absoluteCalendarSlice (p q : ℕ) (β τ : ℝ) : Set (Fin (p+q)→ℝ) :=
  {a | a∈strictAbsoluteCalendar (p+q) β ∧
    (∀ i : Fin p,a (i.castAdd q)<τ) ∧ (∀ i : Fin q,τ<a (i.natAdd p))}

theorem absoluteCalendarSlice_rectangle {p q : ℕ} {β τ : ℝ}
    (hτ : 0≤τ) (hτβ : τ≤β) (x : Fin p→ℝ) (y : Fin q→ℝ) :
    appendAbsoluteClock p q (x,y)∈absoluteCalendarSlice p q β τ ↔
      x∈strictAbsoluteCalendar p τ ∧
        (fun i => y i-τ)∈strictAbsoluteCalendar q (β-τ) := by
  let A := appendAbsoluteClock p q (x,y)
  have hx := appendAbsoluteClock_start (q:=q) x y
  have hy := appendAbsoluteClock_tail (p:=p) x y
  have hcast (i j : Fin p) : i.castAdd q<j.castAdd q ↔ i<j := Iff.rfl
  have hnat (i j : Fin q) : i.natAdd p<j.natAdd p ↔ i<j := by
    change p+i.val<p+j.val ↔ i.val<j.val
    omega
  constructor
  · rintro ⟨hs,hL,hR⟩
    obtain ⟨hB,hM⟩ := (strictAbsoluteCalendar_iff (p+q) β A).mp hs
    constructor
    · apply (strictAbsoluteCalendar_iff p τ x).mpr
      refine ⟨fun i=>⟨?_,?_⟩,?_⟩
      · simpa only [A,hx] using (hB (i.castAdd q)).1
      · simpa only [A,hx] using hL i
      · intro i j h
        simpa only [A,hx] using hM ((hcast i j).mpr h)
    · apply (strictAbsoluteCalendar_iff q (β-τ) _).mpr
      refine ⟨fun i=>⟨?_,?_⟩,?_⟩
      · apply sub_pos.mpr
        simpa only [A,hy] using hR i
      · apply sub_lt_sub_right _ _
        simpa only [A,hy] using (hB (i.natAdd p)).2
      · intro i j h
        apply sub_lt_sub_right _ _
        simpa only [A,hy] using hM ((hnat i j).mpr h)
  · rintro ⟨hxs,hys⟩
    obtain ⟨hX,hZ⟩ := (strictAbsoluteCalendar_iff p τ x).mp hxs
    obtain ⟨hY,hW⟩ := (strictAbsoluteCalendar_iff q (β-τ) _).mp hys
    have hL (i : Fin p) : A (i.castAdd q)<τ := by simpa only [A,hx] using (hX i).2
    have hR (i : Fin q) : τ<A (i.natAdd p) := by
      have h := (hY i).1
      dsimp only [A]
      rw [hy]
      linarith only [h]
    refine ⟨(strictAbsoluteCalendar_iff (p+q) β A).mpr ⟨?_,?_⟩,hL,hR⟩
    · intro i
      refine Fin.addCases (motive:=fun i=>A i∈Ioo 0 β) (fun j=>?_) (fun j=>?_) i
      · dsimp only [A]
        rw [hx]
        exact ⟨(hX j).1,(hX j).2.trans_le hτβ⟩
      · have h := (hY j).2
        dsimp only [A]
        rw [hy]
        exact ⟨hτ.trans_lt (sub_pos.mp (hY j).1),by linarith only [h]⟩
    · intro i j
      refine Fin.addCases (motive:=fun i=>i<j→A i<A j) (fun k=>?_) (fun k=>?_) i
      · refine Fin.addCases (motive:=fun j=>k.castAdd q<j→A (k.castAdd q)<A j)
          (fun l h=>?_) (fun l _=>(hL k).trans (hR l)) j
        dsimp only [A]
        rw [hx,hx]
        exact hZ ((hcast k l).mp h)
      · refine Fin.addCases (motive:=fun j=>k.natAdd p<j→A (k.natAdd p)<A j)
          (fun l h=>?_) (fun l h=>?_) j
        · have hv := Fin.lt_def.mp h
          simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
          omega
        · have hv := hW ((hnat k l).mp h)
          dsimp only [A]
          rw [hy,hy]
          change y k-τ<y l-τ at hv
          linarith only [hv]


/-- Exact real volume of a physical two-cut count cell, preserving both
factorials and the actual second elapsed time. -/
theorem absoluteCalendarSlice_factorial (p q : ℕ) {β τ : ℝ} (hτ : 0≤τ) (hτβ : τ≤β) :
    (volume : Measure (Fin (p+q)→ℝ)).real (absoluteCalendarSlice p q β τ) =
      (τ^p/(p.factorial:ℝ))*((β-τ)^q/(q.factorial:ℝ)) := by
  let S := strictAbsoluteCalendar p τ
  let T := strictAbsoluteCalendar q (β-τ)
  let sh (y : Fin q→ℝ) := fun i=>y i-τ
  have hsh : MeasurePreserving sh (volume : Measure (Fin q→ℝ)) volume := by
    have hs : sh=(fun y => y+(fun _=> -τ)) := by
      funext y i
      simp [sh,sub_eq_add_neg]
    rw [hs]
    exact measurePreserving_add_right (volume : Measure (Fin q→ℝ)) (fun _=> -τ)
  have hrect : (appendAbsoluteClock p q) ⁻¹' absoluteCalendarSlice p q β τ =
      S ×ˢ (sh ⁻¹' T) := by
    ext w
    exact absoluteCalendarSlice_rectangle hτ hτβ w.1 w.2
  have hmeasure := (appendAbsoluteClock_preserving p q).measure_preimage_equiv
    (absoluteCalendarSlice p q β τ)
  rw [hrect,Measure.prod_prod,
    hsh.measure_preimage (strictAbsoluteCalendar_measurable q (β-τ)).nullMeasurableSet] at hmeasure
  rw [measureReal_def,←hmeasure,ENNReal.toReal_mul]
  exact congrArg₂ (·*·) (strict_absolute_calendar_factorial p hτ)
    (strict_absolute_calendar_factorial q (sub_nonneg.mpr hτβ))

/-- The weighted count cells factor before summing Poisson parity. -/
theorem physical_flip_counts_at_cut (p q : ℕ) (Γ : ℝ) {β τ : ℝ}
    (hτ : 0≤τ) (hτβ : τ≤β) :
    Γ^(p+q)*(volume : Measure (Fin (p+q)→ℝ)).real (absoluteCalendarSlice p q β τ) =
      ((Γ*τ)^p/(p.factorial:ℝ))*((Γ*(β-τ))^q/(q.factorial:ℝ)) := by
  rw [absoluteCalendarSlice_factorial p q hτ hτβ,pow_add,mul_pow,mul_pow]
  ring

#print axioms strictAbsoluteCalendar_iff
#print axioms appendAbsoluteClock_preserving
#print axioms absoluteCalendarSlice_rectangle
#print axioms physical_flip_counts_at_cut

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalCyclicFoldedSpinWeight


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def commonPhysicalSpinCalendarAction {n : ℕ} (K : ℝ→ℝ)
    (d : Fin (n+1)→ℝ) (s : Fin (n+1)→Bool) : ℝ :=
  (∑ i,∑ j,physicalSpinSign (s i)*physicalSpinSign (s j)*commonRingCellBlock K d i j)/2

/-- Exactly the common oscillator factor after restoring the finite
Hamiltonian's missing zero-point energy. The factor is the same
in numerator and denominator. -/
def originalCommonRingNormalizer (Ω : J→ℝ) (β : ℝ) : ℝ :=
  Real.exp (β*zeroPoint Ω)*freeSpatialOscillatorFactor Ω β

theorem originalCommonRingNormalizer_pos {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    {β : ℝ} (hβ : 0<β) : 0<originalCommonRingNormalizer Ω β :=
  mul_pos (Real.exp_pos _) (freeSpatialOscillatorFactor_pos hΩ hβ)

theorem spinAfter_join_exact (s : Bool) (n m : ℕ) :
    spinAfter (spinAfter s n) m=spinAfter s (n+m) := by
  induction m with
  | zero => rfl
  | succ m hm =>
    change (!spinAfter (spinAfter s n) m)=(!spinAfter s (n+m))
    rw [hm]

theorem exact_spin_calendar_closes_iff_even (s : Bool) (n : ℕ) :
    s=spinAfter s n ↔ Even n := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩ := he
    have hn : n=2*k := by omega
    rw [hn,spinAfter_two_mul]
    exact iff_of_true rfl ⟨k,by omega⟩
  · rw [spinAfter_odd s ho]
    exact iff_of_false (by cases s <;> decide) (Nat.not_even_iff_odd.mpr ho)

private theorem finite_nat_clock_sum_range (d : ℕ→ℝ) (n : ℕ) :
    (∑ i : Fin (n+1),d i)=orderedClockSum d n := by
  rw [Finset.sum_fin_eq_sum_range]
  unfold orderedClockSum
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

/-- Exact physical two-pinning weight with all oscillator coordinates
integrated, rewritten as the periodized bare-bath source action on its
actual common clock. The sign mark and closed loop parity are untouched. -/
theorem original_twoSlab_exact_folded_spin_weight {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (Γ : ℝ) (g : J→ℝ) (n m : ℕ) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ)
    (hd : ∀i,0<d i) (he : ∀i,0<e i) :
    let ds := extendPositiveClock d hd
    let es := extendPositiveClock e he
    let t := orderedClockSum (fun i => ds i) n
    let r := orderedClockSum (fun i => es i) m
    let β := t+r
    let dt (i : Fin (n+1+m+1)) := twoSlabLengths (fun k=>(ds k:ℝ)) (fun k=>(es k:ℝ)) n i
    let st (s : Bool) (i : Fin (n+1+m+1)) := twoSlabLengths (spinAfter s) (spinAfter (spinAfter s n)) n i
    let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
    originalTwoSlabPhysicalCoefficient hΩ Γ g n m d e =
      (Γ^(n+m)*originalCommonRingNormalizer Ω β)*
        ∑ s : Bool,if Even (n+m) then
          physicalSpinSign s*physicalSpinSign (spinAfter s n)*
            Real.exp (commonPhysicalSpinCalendarAction K dt (st s))
        else 0 := by
  intro ds es t r β dt st K
  let a (l : J) := min (physicalCalendarRate hΩ ds n l) (physicalCalendarRate hΩ es m l)
  have ha (l : J) : 0<a l :=
    lt_min (physicalCalendarRate_pos hΩ ds n l) (physicalCalendarRate_pos hΩ es m l)
  have hD (l : J) (k : ℕ) (hk : k≤n) : a l≤diagRate (Ω l) (ds k)/8 :=
    (min_le_left _ _).trans (physicalCalendarRate_bound hΩ ds n l k hk)
  have hE (l : J) (k : ℕ) (hk : k≤m) : a l≤diagRate (Ω l) (es k)/8 :=
    (min_le_right _ _).trans (physicalCalendarRate_bound hΩ es m l k hk)
  have hdt (i : Fin (n+1+m+1)) : 0<dt i := by
    unfold dt twoSlabLengths
    split
    · exact (ds i).property
    · exact (es (i.val-(n+1))).property
  have hb : (∑ i,dt i)=β := by
    unfold dt β t r
    rw [finite_nat_clock_sum_range,twoSlab_clockSum]
  have hA (s : Bool) :
      physicalModesCalendarAction Ω g dt (st s) =
        commonPhysicalSpinCalendarAction K dt (st s) := by
    have h := physical_modes_action_is_common_ring hΩ g dt hdt (st s)
    dsimp only at h
    rw [hb] at h
    exact h
  have hI (s : Bool) :
      (∫ x,∫ y,(physicalCalendarKernel hΩ g (spinAfter s n) es a ha m hE).value y x*
        (physicalCalendarKernel hΩ g s ds a ha n hD).value x y) =
          Real.exp (commonPhysicalSpinCalendarAction K dt (st s))*freeSpatialOscillatorFactor Ω β := by
    rw [actual_physical_twoSlab_calendar_influence hΩ g s (spinAfter s n) ds es a ha n m hD hE]
    change Real.exp (physicalModesCalendarAction Ω g dt (st s))*freeSpatialOscillatorFactor Ω β=_
    rw [hA]
  rw [originalTwoSlabPhysicalCoefficient,dif_pos hd,dif_pos he,Finset.mul_sum]
  change (∑ s : Bool,if s=spinAfter s (n+m) then
    (physicalSpinSign s*physicalSpinSign (spinAfter s n)*(Γ^n*Real.exp (t*zeroPoint Ω))*
      (Γ^m*Real.exp (r*zeroPoint Ω)))*
      (∫ x,∫ y,(physicalCalendarKernel hΩ g (spinAfter s n) es a ha m hE).value y x*
        (physicalCalendarKernel hΩ g s ds a ha n hD).value x y)
    else 0)=_
  apply Finset.sum_congr rfl
  intro s _
  by_cases hc : Even (n+m)
  · rw [if_pos ((exact_spin_calendar_closes_iff_even s _).mpr hc),if_pos hc,
      hI,originalCommonRingNormalizer,pow_add]
    have hsum : t*zeroPoint Ω+r*zeroPoint Ω=β*zeroPoint Ω := by dsimp [β]; ring
    have hexp : Real.exp (t*zeroPoint Ω)*Real.exp (r*zeroPoint Ω)=Real.exp (β*zeroPoint Ω) := by
      rw [←Real.exp_add,hsum]
    rw [←hexp]
    ring
  · rw [if_neg (fun h=>hc ((exact_spin_calendar_closes_iff_even s _).mp h)),if_neg hc,mul_zero]

#print axioms original_twoSlab_exact_folded_spin_weight

end SK.PhysicalRenewal.Mehl
