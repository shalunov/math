module

public import SKOriginalUnitTapeCylinderLaw
public import SKNativeThresholdPhase
public import SKNativeThresholdScaleCore
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section



-- SOURCE UNIT SKR102UnitIntegerWindow.lean


namespace Marked.UnitGlue

/-- The real observations are expressed in the elapsed clock of an integer
window, without rounding or moving any individual observation. -/
def elapsedWindow {k : ℕ} (lo : ℤ) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => x i - (lo : ℝ)

theorem elapsedWindow_strictMono {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    (lo : ℤ) : StrictMono (elapsedWindow lo x) := by
  intro i j hij
  exact sub_lt_sub_right (hx hij) (lo : ℝ)

theorem elapsedWindow_embedding {k : ℕ} (lo : ℤ) (x : Fin k → ℝ) :
    (fun i => (lo : ℝ) + elapsedWindow lo x i) = x := by
  funext i
  change (lo : ℝ) + (x i - (lo : ℝ)) = x i
  linarith

/-- Every real increment, not just a unit-block increment, is preserved. -/
theorem elapsedWindow_sub {k : ℕ} (lo : ℤ) (x : Fin k → ℝ) (i j : Fin k) :
    elapsedWindow lo x i - elapsedWindow lo x j = x i - x j := by
  change (x i - (lo : ℝ)) - (x j - (lo : ℝ)) = x i - x j
  linarith

/-- One strictly padded integer window contains the entire ordered family
(in particular, it can be the family consisting of all past and next reads).
Choosing an integer anchor strictly left of the first read and an integer
length strictly greater than the translated last read avoids both seams. -/
theorem exists_strict_integer_window {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) :
    ∃ (lo : ℤ) (k : ℕ), ∀ i, 0 < x i - (lo : ℝ) ∧ x i - (lo : ℝ) < (k : ℝ) := by
  obtain ⟨p, hp⟩ := exists_nat_gt (-(x 0))
  let lo : ℤ := -(p : ℤ)
  have e : (lo : ℝ) = -(p : ℝ) := by simp [lo]
  obtain ⟨k, hk⟩ := exists_nat_gt (x (Fin.last n) - (lo : ℝ))
  refine ⟨lo, k, fun i => ⟨?_, ?_⟩⟩
  · have hmin : x 0 ≤ x i := hx.monotone (Fin.zero_le i)
    linarith
  · have hmax : x i ≤ x (Fin.last n) := hx.monotone (Fin.le_last i)
    linarith

end Marked.UnitGlue

-- SOURCE UNIT SKR102UnitWindowCylinderTransport.lean


noncomputable section
open MeasureTheory Set
open SK.PhysicalRenewal.Mehl

namespace Marked.UnitGlue

theorem elapsedWindow_piecesP {n : ℕ} (Γ : ℝ) (lo : ℤ) (x : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → Bool) : piecesP Γ (elapsedWindow lo x) a = piecesP Γ x a := by
  simp only [piecesP, elapsedWindow_sub]

/-- Transport the literal original ordered cylinder to the finite clock
on one integer window. This holds for all labels simultaneously and
uses the exact whole-line pushforward, not a restarted subsequence. -/
theorem original_cylinder_in_elapsed_window {n : ℕ} (lo : ℤ) (k : ℕ)
    (x : Fin (n + 1) → ℝ) (a : Fin (n + 1) → Bool)
    (h : ∀ i, elapsedWindow lo x i ∈ Icc (0 : ℝ) (k : ℝ)) :
    unitTelegraphPrior (cylP x a) =
      originalFairClockMeasure 1 k (finitePhysicalClockReadings (elapsedWindow lo x) a) := by
  have eq : cylP x a = finitePhysicalClockReadings x a := by
    ext y
    exact ⟨fun he i => congrFun he i, fun he => funext he⟩
  rw [eq]
  simpa only [elapsedWindow_embedding] using tape_finite_read_clock lo k (elapsedWindow lo x) a h

/-- All finite readings use one strictly padded window, without any
alteration of their order, bit labels, or the source product of gap weights. -/
theorem original_cylinder_has_strict_elapsed_window {n : ℕ} (x : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → Bool) (hx : StrictMono x) :
    ∃ (lo : ℤ) (k : ℕ),
      (∀ i, 0 < elapsedWindow lo x i ∧ elapsedWindow lo x i < (k : ℝ)) ∧
      StrictMono (elapsedWindow lo x) ∧
      piecesP 1 (elapsedWindow lo x) a = piecesP 1 x a ∧
      unitTelegraphPrior (cylP x a) =
        originalFairClockMeasure 1 k (finitePhysicalClockReadings (elapsedWindow lo x) a) := by
  obtain ⟨lo, k, h⟩ := exists_strict_integer_window x hx
  exact ⟨lo, k, h, elapsedWindow_strictMono hx lo, elapsedWindow_piecesP 1 lo x a,
    original_cylinder_in_elapsed_window lo k x a
      (fun i => ⟨(h i).1.le, (h i).2.le⟩)⟩

end Marked.UnitGlue

-- SOURCE UNIT SKR102TelegraphRatePFromCylinders.lean


noncomputable section
open MeasureTheory
namespace Marked

/-- Literal finite joint law on the actual whole-line right-continuous
path space. It is equivalent to the fair/independent increment API. -/
def R102OrderedTelegraphCylinders (Γ : ℝ) (μ : Measure PathP) : Prop :=
  ∀ {n : ℕ} (x : Fin (n+1)→ℝ) (a : Fin (n+1)→Bool),
    StrictMono x → μ.real (cylP x a)=(1/2)*piecesP Γ x a

theorem r102_rateP_of_ordered_cylinders {Γ : ℝ} {μ : Measure PathP}
    (law : R102OrderedTelegraphCylinders Γ μ) : RateP Γ μ := by
  constructor
  · intro t b
    let x : Fin 1→ℝ := fun _=>t
    let a : Fin 1→Bool := fun _=>b
    have hx : StrictMono x := by
      intro i j h
      have hi := i.isLt
      have hj := j.isLt
      change i.val<j.val at h
      omega
    simpa [eventZero,x,a,piecesP] using law x a hx
  · intro n x a t b hx ht
    let y : Fin (n+1+1)→ℝ := Fin.snoc x t
    let c : Fin (n+1+1)→Bool := Fin.snoc a b
    have hCast (i : Fin n) : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
    have hLast : (Fin.last n).succ=Fin.last (n+1) := Fin.ext rfl
    have hy : StrictMono y := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [y,hLast,Fin.snoc_castSucc,Fin.snoc_last] using ht
      · simpa only [y,hCast,Fin.snoc_castSucc] using hx (Fin.castSucc_lt_succ (i:=j))
    calc
      μ.real (cylP x a ∩ {v | bitP v t=b}) = μ.real (cylP y c) := by
        rw [cylinderStep]
        simp only [y,c,Fin.snoc_castSucc,Fin.snoc_last]
      _ = (1/2)*piecesP Γ y c := law y c hy
      _ = μ.real (cylP x a)*poissonP (Γ*(t-x (Fin.last n))) (a (Fin.last n)) b := by
        rw [law x a hx]
        simp only [piecesP,Fin.prod_univ_castSucc,y,c,hCast,hLast,
          Fin.snoc_castSucc,Fin.snoc_last,poissonTransition,mul_assoc]

theorem r102_rateP_iff_ordered_cylinders {Γ : ℝ} {μ : Measure PathP} :
    RateP Γ μ ↔ R102OrderedTelegraphCylinders Γ μ :=
  ⟨fun h {_} x a hx=>priorRestriction h x hx a,r102_rateP_of_ordered_cylinders⟩

end Marked

-- SOURCE UNIT SKR102TelegraphRateFamilyFromOne.lean


noncomputable section
open MeasureTheory Marked
namespace SKCold

/-- Dilate a single honest whole-line path law at positive rates. The
value at nonpositive r is only to make a total family; RateFamily
neither reads nor constrains that branch. -/
def originalRateMeasureFromOne (μ₁ : Measure PathP) (r : ℝ) : Measure PathP :=
  if hr : 0<r then Measure.map (DilateTape hr) μ₁ else μ₁

instance originalRateMeasureFromOne_prob (μ₁ : Measure PathP)
    [IsProbabilityMeasure μ₁] (r : ℝ) :
    IsProbabilityMeasure (originalRateMeasureFromOne μ₁ r) := by
  unfold originalRateMeasureFromOne
  split
  · rename_i hr
    exact ((Measure.isProbabilityMeasure_map_iff (DilateTape_meas hr).aemeasurable).2 inferInstance)
  · infer_instance

/-- The exact seed is a unit-rate, fair, right-continuous original
telegraph law on the whole line, not a probability on a fixed window. -/
theorem original_rateFamily_from_rateOne {μ₁ : Measure PathP}
    [IsProbabilityMeasure μ₁] (h₁ : RateP 1 μ₁) :
    RateFamily (originalRateMeasureFromOne μ₁) := by
  intro r hr
  simpa only [originalRateMeasureFromOne,dif_pos hr,mul_one] using rate_map_dilateTape hr h₁

/-- The stock line family has no additional existence requirement
beyond one unit-rate law. -/
theorem original_rateFamily_probability_iff_rateOne :
    (∃ μ₁ : ProbabilityMeasure PathP, RateP 1 μ₁.toMeasure) ↔
      ∃ μ : ℝ→ProbabilityMeasure PathP, ∀ r>0, RateP r (μ r).toMeasure := by
  constructor
  · rintro ⟨μ₁,h₁⟩
    exact ⟨fun r=>⟨originalRateMeasureFromOne μ₁.toMeasure r,inferInstance⟩,
      original_rateFamily_from_rateOne h₁⟩
  · rintro ⟨μ,h⟩
    exact ⟨μ 1,h 1 one_pos⟩

end SKCold

-- SOURCE UNIT SKR102OriginalClockEndpointMarginal.lean


noncomputable section
open Set MeasureTheory Finset Marked
open scoped ENNReal BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

private theorem exact_clock_fair_probability {β : ℝ} (hb : 0≤β) :
    IsProbabilityMeasure (originalFairClockMeasure 1 β) := by
  have hf := originalFixedSpinClockMeasure_probability 1 β zero_le_one hb false
  have ht := originalFixedSpinClockMeasure_probability 1 β zero_le_one hb true
  constructor
  rw [originalFairClockMeasure,Measure.smul_apply,Measure.add_apply,hf.measure_univ,ht.measure_univ]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Split after any fixed existing condition, not an independence assumption. -/
private theorem split_clock_pin (μ : Measure PathP) [IsFiniteMeasure μ]
    {A : Set PathP} (hA : MeasurableSet A) (t : ℝ) :
    μ.real A = μ.real (A∩physicalClockPinnedAt t false)
      + μ.real (A∩physicalClockPinnedAt t true) := by
  have hd : Disjoint (A∩physicalClockPinnedAt t false) (A∩physicalClockPinnedAt t true) := by
    refine Set.disjoint_left.mpr ?_
    intro y l r
    have h₀ : bitP y t=false := l.2
    have h₁ : bitP y t=true := r.2
    exact Bool.false_ne_true (h₀.symm.trans h₁)
  have hu : (A∩physicalClockPinnedAt t false)∪(A∩physicalClockPinnedAt t true)=A := by
    ext y
    constructor
    · rintro (h|h)
      · exact h.1
      · exact h.1
    · intro h
      cases e : bitP y t
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,e⟩
  calc
    _ = μ.real ((A∩physicalClockPinnedAt t false)∪(A∩physicalClockPinnedAt t true)) :=
      congrArg μ.real hu.symm
    _ = _ := by
      simp only [measureReal_def]
      rw [measure_union hd (hA.inter (physicalClockPinnedAt_measurable _ _)),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

private theorem clock_outer_append_mono {n : ℕ} {x : Fin (n+1)→ℝ} {a b : ℝ}
    (hx : StrictMono x) (ha : a<x 0) (hb : x (Fin.last n)<b) :
    StrictMono (Fin.snoc (Fin.cons a x) b : Fin (n+3)→ℝ) := by
  have hCons : StrictMono (Fin.cons a x) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ] using ha
    · simpa only [Fin.castSucc_succ,Fin.cons_succ] using
        hx (Fin.castSucc_lt_succ (i:=j))
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have hLast : (Fin.cons a x : Fin (n+2)→ℝ) (Fin.last (n+1))<b := by
      rw [←Fin.succ_last n,Fin.cons_succ]
      exact hb
    simpa only [Fin.succ_last,Fin.snoc_castSucc,Fin.snoc_last] using hLast
  · simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using
      hCons (Fin.castSucc_lt_succ (i:=j))

private theorem padded_physical_cylinder {n : ℕ} (x : Fin (n+1)→ℝ) (z : Fin (n+1)→Bool)
    (β : ℝ) (l r : Bool) :
    finitePhysicalClockReadings (Fin.snoc (Fin.cons 0 x) β) (Fin.snoc (Fin.cons l z) r) =
      (finitePhysicalClockReadings x z ∩ physicalClockPinnedAt 0 l) ∩
        physicalClockPinnedAt β r := by
  ext y
  constructor
  · intro hy
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      simpa only [Fin.snoc_castSucc,Fin.cons_succ] using hy i.succ.castSucc
    · have e := hy (0 : Fin (n+2)).castSucc
      simpa only [physicalClockPinnedAt,mem_ofPred_eq,Fin.snoc_castSucc,Fin.cons_zero] using e
    · have e := hy (Fin.last (n+2))
      simpa only [physicalClockPinnedAt,mem_ofPred_eq,Fin.snoc_last] using e
  · rintro ⟨⟨hM,hL⟩,hR⟩ i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.snoc_last,physicalClockPinnedAt,mem_ofPred_eq] using hR
    · refine Fin.cases ?_ (fun k=>?_) j
      · simpa only [Fin.snoc_castSucc,Fin.cons_zero,physicalClockPinnedAt,mem_ofPred_eq] using hL
      · simpa only [Fin.snoc_castSucc,Fin.cons_succ] using hM k

private theorem padded_fair_real {n : ℕ} {β : ℝ} (hb : 0≤β)
    (x : Fin (n+1)→ℝ) (z : Fin (n+1)→Bool) (hx : StrictMono x)
    (h0 : 0<x 0) (hEnd : x (Fin.last n)<β) (l r : Bool) :
    (originalFairClockMeasure 1 β).real
      ((finitePhysicalClockReadings x z ∩ physicalClockPinnedAt 0 l) ∩
        physicalClockPinnedAt β r) =
      (1/2)*Marked.step (Marked.rho 1 (x 0)) l (z 0)*Marked.piecesP 1 x z*
        Marked.step (Marked.rho 1 (β-x (Fin.last n))) (z (Fin.last n)) r := by
  let X : Fin (n+3)→ℝ := Fin.snoc (Fin.cons 0 x) β
  let Z : Fin (n+3)→Bool := Fin.snoc (Fin.cons l z) r
  have hX : StrictMono X := clock_outer_append_mono hx h0 hEnd
  have hStart : X 0=0 := by
    change X (0 : Fin (n+2)).castSucc=0
    simp only [X,Fin.snoc_castSucc,Fin.cons_zero]
  have hLast : X (Fin.last (n+2))=β := Fin.snoc_last _ _
  have hFirst : Z 0=l := by
    change Z (0 : Fin (n+2)).castSucc=l
    simp only [Z,Fin.snoc_castSucc,Fin.cons_zero]
  let E := finitePhysicalClockReadings X Z
  let P (i : Fin (n+2)) :=
    Marked.poissonP (1*(X i.succ-X i.castSucc)) (Z i.castSucc) (Z i.succ)
  have hP (i : Fin (n+2)) : 0≤P i := by
    unfold P
    rw [Marked.poissonTransition]
    exact (Marked.step_pos (Marked.rho_range one_pos
      (sub_pos.mpr (hX (Fin.castSucc_lt_succ (i:=i))))) _ _).le
  have hFair : originalFairClockMeasure 1 β E =
      (2:ℝ≥0∞)⁻¹*(∏ i : Fin (n+2),ENNReal.ofReal (P i)) := by
    unfold E
    rw [originalFairClockMeasure,Measure.smul_apply,Measure.add_apply,
      original_fixed_spin_all_finite_cylinders 1 zero_le_one (n+2) hb X Z hX hStart hLast false,
      original_fixed_spin_all_finite_cylinders 1 zero_le_one (n+2) hb X Z hX hStart hLast true,
      hFirst]
    cases l <;> simp [P]
  rw [←padded_physical_cylinder,measureReal_def]
  change (originalFairClockMeasure 1 β E).toReal=_
  rw [hFair]
  have hReal (i) : (ENNReal.ofReal (P i)).toReal=P i := ENNReal.toReal_ofReal (hP i)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,ENNReal.toReal_prod,hReal]
  have hXmid (i : Fin (n+1)) : X i.succ.castSucc=x i := by
    simp only [X,Fin.snoc_castSucc,Fin.cons_succ]
  have hZmid (i : Fin (n+1)) : Z i.succ.castSucc=z i := by
    simp only [Z,Fin.snoc_castSucc,Fin.cons_succ]
  have eL : P 0=Marked.step (Marked.rho 1 (x 0)) l (z 0) := by
    change Marked.poissonP (1*(X (0 : Fin (n+1)).succ.castSucc-X 0)) (Z 0)
      (Z (0 : Fin (n+1)).succ.castSucc)=_
    rw [hXmid,hStart,hFirst,hZmid,sub_zero,Marked.poissonTransition]
  have eR : P (Fin.last (n+1))=
      Marked.step (Marked.rho 1 (β-x (Fin.last n))) (z (Fin.last n)) r := by
    change Marked.poissonP (1*(X (Fin.last (n+2))-X (Fin.last n).succ.castSucc))
      (Z (Fin.last n).succ.castSucc) (Z (Fin.last (n+2)))=_
    rw [hLast,hXmid,hZmid]
    have eZ : Z (Fin.last (n+2))=r := by simp only [Z,Fin.snoc_last]
    rw [eZ,Marked.poissonTransition]
  have eM (i : Fin n) : P i.succ.castSucc=
      Marked.step (Marked.rho 1 (x i.succ-x i.castSucc)) (z i.castSucc) (z i.succ) := by
    change Marked.poissonP (1*(X i.succ.succ.castSucc-X i.castSucc.succ.castSucc))
      (Z i.castSucc.succ.castSucc) (Z i.succ.succ.castSucc)=_
    rw [hXmid,hXmid,hZmid,hZmid,Marked.poissonTransition]
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ,eR]
  simp only [Fin.castSucc_zero,eL,eM]
  unfold Marked.piecesP
  ring

/-- Sum both endpoint bits in the exact finite original clock law.
The observation times may be arbitrary real strictly interior points. -/
theorem original_fair_clock_interior_ordered {n : ℕ} {β : ℝ} (hb : 0≤β)
    (x : Fin (n+1)→ℝ) (z : Fin (n+1)→Bool) (hx : StrictMono x)
    (h0 : 0<x 0) (hEnd : x (Fin.last n)<β) :
    (originalFairClockMeasure 1 β).real (finitePhysicalClockReadings x z)=
      (1/2)*Marked.piecesP 1 x z := by
  let μ := originalFairClockMeasure 1 β
  let S := finitePhysicalClockReadings x z
  have : IsProbabilityMeasure μ := exact_clock_fair_probability hb
  have hm : MeasurableSet S := finitePhysicalClockReadings_measurable x z
  change μ.real S = _
  rw [split_clock_pin μ hm 0,
    split_clock_pin μ (hm.inter (physicalClockPinnedAt_measurable 0 false)) β,
    split_clock_pin μ (hm.inter (physicalClockPinnedAt_measurable 0 true)) β]
  simp only [μ,S,padded_fair_real hb x z hx h0 hEnd]
  have rowSum (q : ℝ) (b : Bool) : Marked.step (Marked.rho 1 q) b false+Marked.step (Marked.rho 1 q) b true=1 := by
    cases b <;> simp [Marked.step,Marked.sg] <;> ring
  have sym (q : ℝ) (a b : Bool) : Marked.step (Marked.rho 1 q) a b=Marked.step (Marked.rho 1 q) b a := by
    unfold Marked.step
    ring
  have hL : Marked.step (Marked.rho 1 (x 0)) false (z 0)+Marked.step (Marked.rho 1 (x 0)) true (z 0)=1 := by
    rw [sym _ false (z 0),sym _ true (z 0)]
    exact rowSum _ _
  have hR := rowSum (β-x (Fin.last n)) (z (Fin.last n))
  linear_combination
    ((1/2)*Marked.piecesP 1 x z*(Marked.step (Marked.rho 1 (x 0)) false (z 0)
      +Marked.step (Marked.rho 1 (x 0)) true (z 0))) * hR + ((1/2)*Marked.piecesP 1 x z) * hL

end SK.PhysicalRenewal.Mehl

-- SOURCE UNIT SKR102OriginalTelegraphConcreteRateFamily.lean


noncomputable section
open MeasureTheory Marked
open SK.PhysicalRenewal.Mehl
namespace SKCold

/-- Genuine rate-one path prior: independent original fixed-spin blocks
and a fair sign, on the exact whole-line right-continuous PathP. -/
theorem original_unit_telegraph_ordered_cylinders :
    R102OrderedTelegraphCylinders 1 UnitGlue.unitTelegraphPrior := by
  intro n x z hx
  obtain ⟨lo,k,hI,hOrd,hPieces,hM⟩ := UnitGlue.original_cylinder_has_strict_elapsed_window x z hx
  change (UnitGlue.unitTelegraphPrior (cylP x z)).toReal=_
  rw [hM]
  change (originalFairClockMeasure 1 k).real
    (finitePhysicalClockReadings (UnitGlue.elapsedWindow lo x) z)=_
  rw [original_fair_clock_interior_ordered (Nat.cast_nonneg k)
    (UnitGlue.elapsedWindow lo x) z hOrd (hI 0).1 (hI (Fin.last n)).2,hPieces]

theorem original_unit_telegraph_rate :
    RateP 1 UnitGlue.unitTelegraphPrior :=
  r102_rateP_of_ordered_cylinders original_unit_telegraph_ordered_cylinders

/-- This is the positive-rate family used by the original canonical line.
The whole-line seed is exactly the pushforward underlying
`SKCold.originalUnitRateSeed`; no second law is selected. -/
def originalTelegraphRateMeasure (r : ℝ) : Measure PathP :=
  originalRateMeasureFromOne UnitGlue.unitTelegraphPrior r

instance originalTelegraphRateMeasure_prob (r : ℝ) :
    IsProbabilityMeasure (originalTelegraphRateMeasure r) := by
  unfold originalTelegraphRateMeasure
  infer_instance

theorem original_telegraph_rate_family :
    RateFamily originalTelegraphRateMeasure :=
  original_rateFamily_from_rateOne original_unit_telegraph_rate

end SKCold
