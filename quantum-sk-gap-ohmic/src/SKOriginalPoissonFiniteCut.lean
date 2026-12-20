module

public import SKOriginalExactCircleMatching
public import DLRPrior
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fin.VecNotation

@[expose] public section


-- SOURCE SEGMENT SKExactSingleCutPoissonParity


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem spinAfter_eq_RateP_nextBit (s : Bool) (n : ℕ) :
    spinAfter s n=Marked.nextBit n s := by
  rcases Nat.even_or_odd n with he|ho
  · rw [Marked.nextBit,if_pos he]
    obtain ⟨k,hk⟩ := he
    rw [show n=2*k by omega,spinAfter_two_mul]
  · rw [Marked.nextBit,if_neg (Nat.not_even_iff_odd.mpr ho),spinAfter_odd s ho]

private def normalizedClippedParityCount (u : ℝ) (a b : Bool) (n : ℕ) : ℝ :=
  if spinAfter a n=b then Real.exp (-u)*(u^n/(n.factorial:ℝ)) else 0

private theorem normalizedClippedParityCount_nonneg {u : ℝ} (hu : 0≤u)
    (a b : Bool) (n : ℕ) : 0≤normalizedClippedParityCount u a b n := by
  unfold normalizedClippedParityCount
  split
  · exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg hu _) (by positivity))
  · exact le_rfl

private theorem normalizedClippedParityCount_summable_norm {u : ℝ} (hu : 0≤u)
    (a b : Bool) : Summable (fun n => ‖normalizedClippedParityCount u a b n‖) := by
  have hnorm (n : ℕ) : ‖normalizedClippedParityCount u a b n‖=
      normalizedClippedParityCount u a b n :=
    Real.norm_of_nonneg (normalizedClippedParityCount_nonneg hu a b n)
  simp_rw [hnorm]
  have hs : HasSum (fun n : ℕ => u^n/(n.factorial:ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  apply Summable.of_nonneg_of_le (normalizedClippedParityCount_nonneg hu a b) _
    (hs.summable.mul_left (Real.exp (-u)))
  intro n
  unfold normalizedClippedParityCount
  split
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg hu _) (by positivity))

private theorem normalizedClippedParityCount_tsum (u : ℝ) (a b : Bool) :
    (∑' n,normalizedClippedParityCount u a b n)=Marked.poissonP u a b := by
  unfold normalizedClippedParityCount Marked.poissonP
  simp_rw [spinAfter_eq_RateP_nextBit]

/-- Raw normalized-at-both-ends path count at one actual physical cut.
Every positive-density count cell is kept; no postselection on only
zero or one jump has taken place. -/
def physicalFixedCutCounts (Γ β τ : ℝ) (a b c : Bool) : ℝ :=
  ∑' w : ℕ×ℕ, if spinAfter a w.1=b ∧ spinAfter b w.2=c then
    Γ^(w.1+w.2)*(volume : Measure (Fin (w.1+w.2)→ℝ)).real
      (absoluteCalendarSlice w.1 w.2 β τ)
    else 0

/-- The exact finite clock has the two literal Poisson parity
transition factors. This is the physical cut calculation, not an
axiom identifying an operator trace with the Markov path prior. -/
theorem physical_one_cut_count_matches_RateP (Γ β τ : ℝ) (hΓ : 0≤Γ)
    (hτ : 0≤τ) (hτβ : τ≤β) (a b c : Bool) :
    Real.exp (-Γ*β)*physicalFixedCutCounts Γ β τ a b c =
      Marked.poissonP (Γ*τ) a b * Marked.poissonP (Γ*(β-τ)) b c := by
  let u := Γ*τ
  let v := Γ*(β-τ)
  have hu : 0≤u := mul_nonneg hΓ hτ
  have hv : 0≤v := mul_nonneg hΓ (sub_nonneg.mpr hτβ)
  rw [← normalizedClippedParityCount_tsum u a b,← normalizedClippedParityCount_tsum v b c,
    tsum_mul_tsum_of_summable_norm (normalizedClippedParityCount_summable_norm hu a b)
      (normalizedClippedParityCount_summable_norm hv b c)]
  unfold physicalFixedCutCounts
  rw [←tsum_mul_left]
  apply tsum_congr
  intro w
  change Real.exp (-Γ*β)*(if spinAfter a w.1=b ∧ spinAfter b w.2=c then
    Γ^(w.1+w.2)*(volume : Measure (Fin (w.1+w.2)→ℝ)).real (absoluteCalendarSlice w.1 w.2 β τ)
    else 0)=normalizedClippedParityCount u a b w.1*normalizedClippedParityCount v b c w.2
  have hE : Real.exp (-Γ*β)=Real.exp (-u)*Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    unfold u v
    ring
  by_cases ha : spinAfter a w.1=b <;> by_cases hb : spinAfter b w.2=c
  · rw [if_pos ⟨ha,hb⟩,normalizedClippedParityCount,normalizedClippedParityCount,if_pos ha,if_pos hb,
      physical_flip_counts_at_cut w.1 w.2 Γ hτ hτβ,hE]
    change Real.exp (-u)*Real.exp (-v)*(u^w.1/(w.1.factorial:ℝ)*(v^w.2/(w.2.factorial:ℝ)))=_
    ring
  · simp [ha,hb,normalizedClippedParityCount]
  · simp [ha,hb,normalizedClippedParityCount]
  · simp [ha,hb,normalizedClippedParityCount]

/-- Actual measure of the three finite spin readings. For a closed
record use c=a. This compares the underlying unweighted readings; the
full continuously tilted thermal law needs all finite reading sets. -/
theorem actual_three_reading_RateP_count {μ : Measure Marked.PathP} {Γ β τ : ℝ}
    (prior : Marked.RateP Γ μ) (hΓ : 0≤Γ) (hτ : 0<τ) (hτβ : τ<β)
    (a b c : Bool) :
    μ.real (Marked.cylP ![0,τ,β] ![a,b,c]) =
      (1/2)*Real.exp (-Γ*β)*physicalFixedCutCounts Γ β τ a b c := by
  have hx : StrictMono (![0,τ,β] : Fin 3→ℝ) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hτ
    · exact hτβ
  rw [Marked.priorRestriction prior _ hx]
  rw [mul_assoc,physical_one_cut_count_matches_RateP Γ β τ hΓ hτ.le hτβ.le a b c]
  unfold Marked.piecesP
  rw [Fin.prod_univ_two]
  change (1/2)*(Marked.step (Marked.rho Γ (τ-0)) a b *
    Marked.step (Marked.rho Γ (β-τ)) b c)=_
  rw [sub_zero,Marked.poissonTransition,Marked.poissonTransition]

#print axioms physical_one_cut_count_matches_RateP
#print axioms actual_three_reading_RateP_count

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKAbsoluteClockExhaustiveCut


noncomputable section
open Set MeasureTheory Filter

namespace SK.PhysicalRenewal.Mehl

/-- An ordered calendar's literal boundary after the last jump below
one real cut. It is not a fixed schedule or an expected count. -/
def AbsoluteClockCutBoundary {n : ℕ} (d : Fin n→ℝ) (τ : ℝ) (k : ℕ) : Prop :=
  k ≤ n ∧ (∀ i : Fin n, i.val < k → d i < τ) ∧ (∀ i : Fin n, k ≤ i.val → τ < d i)

theorem absolute_clock_unique_cut_boundary {n : ℕ} {d : Fin n→ℝ} (hd : StrictMono d)
    (τ : ℝ) (ht : ∀ i,d i≠τ) : ∃! k,AbsoluteClockCutBoundary d τ k := by
  classical
  let P (k : ℕ) := ∀ i : Fin n, k ≤ i.val → τ ≤ d i
  have htop : P n := by
    intro i hni
    exact False.elim (Nat.not_le_of_lt i.isLt hni)
  have hex : ∃ k,P k := ⟨n,htop⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkn : k≤n := Nat.find_min' hex htop
  have hpre (i : Fin n) (hi : i.val<k) : d i<τ := by
    by_contra hh
    have hP : P i.val := by
      intro j hj
      exact (le_of_not_gt hh).trans (hd.monotone (show i≤j from hj))
    exact Nat.not_le_of_lt hi (Nat.find_min' hex hP)
  have hpost (i : Fin n) (hi : k ≤ i.val) : τ<d i :=
    lt_of_le_of_ne (hk i hi) (Ne.symm (ht i))
  refine ⟨k,⟨hkn,hpre,hpost⟩,?_⟩
  intro j hj
  rcases lt_trichotomy j k with h|h|h
  · let i : Fin n := ⟨j,h.trans_le hkn⟩
    exact False.elim ((not_lt_of_ge (hj.2.2 i le_rfl).le) (hpre i h))
  · exact h
  · let i : Fin n := ⟨k,h.trans_le hj.1⟩
    exact False.elim ((not_lt_of_ge (hpost i le_rfl).le) (hj.2.1 i h))

/-- The positive-measure ordered physical clock is actually exhausted
by the distinct cut-count cells. No endpoint or calendar is silently
dropped in the ensuing parity sum. -/
theorem absolute_clock_cut_partition_ae (n : ℕ) (β τ : ℝ) :
    ∀ᵐ d ∂((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)),
      ∃! k,AbsoluteClockCutBoundary d τ k := by
  have hc (i : Fin n) :
      ∀ᵐ d ∂((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)),d i≠τ := by
    rw [ae_iff]
    simpa only [not_ne_iff] using strict_absolute_calendar_cut_null i τ β
  filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable n β),
    Filter.eventually_all.mpr hc] with d hd hD
  exact absolute_clock_unique_cut_boundary ((strictAbsoluteCalendar_iff n β d).mp hd).2 τ hD

/-- A finite number of true cuts can be evaluated simultaneously after
removing a null set, which is needed for literal sampling arrays. -/
theorem absolute_clock_many_cuts_partition_ae {L : Type*} [Finite L]
    (n : ℕ) (β : ℝ) (τ : L→ℝ) :
    ∀ᵐ d ∂((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)),
      ∀ l,∃! k,AbsoluteClockCutBoundary d (τ l) k :=
  Filter.eventually_all.mpr (fun l=>absolute_clock_cut_partition_ae n β (τ l))

#print axioms absolute_clock_cut_partition_ae
#print axioms absolute_clock_many_cuts_partition_ae

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualCalendarGapGeometry


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem absoluteCalendarGaps_total (n : ℕ) (β : ℝ) (a : Fin n→ℝ) :
    (∑ i,absoluteCalendarGaps n β a i)=β := by
  induction n generalizing β with
  | zero => simp [absoluteCalendarGaps]
  | succ n hn =>
    rw [absoluteCalendarGaps,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    rw [hn]
    ring

theorem absoluteCalendarGaps_pos (n : ℕ) {β : ℝ} (hβ : 0<β)
    {a : Fin n→ℝ} (ha : a∈strictAbsoluteCalendar n β) :
    ∀ i,0<absoluteCalendarGaps n β a i := by
  induction n generalizing β with
  | zero => exact fun _=>hβ
  | succ n hn =>
    rcases ha with ⟨hL,hP⟩
    intro i
    refine Fin.lastCases (motive:=fun i=>0<absoluteCalendarGaps (n+1) β a i) ?_ (fun j=>?_) i
    · simpa only [absoluteCalendarGaps,Fin.snoc_last] using sub_pos.mpr hL.2
    · simpa only [absoluteCalendarGaps,Fin.snoc_castSucc] using hn hL.1 hP j

def finiteGapPrefix {n : ℕ} (d : Fin (n+1)→ℝ) (m : ℕ) : ℝ :=
  ∑ k∈range m,if h : k<n+1 then d ⟨k,h⟩ else 0

theorem ringCellStart_prefix {n : ℕ} (d : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    ringCellStart d i=finiteGapPrefix d i.val := by
  unfold ringCellStart actualRootedTime
  simp only [Fin.val_zero,Nat.zero_le,if_true]
  change finiteGapPrefix d i.val-finiteGapPrefix d 0=_
  simp [finiteGapPrefix]

theorem ringCellStart_succ_eq_next {n : ℕ} (d : Fin (n+1)→ℝ) (i : Fin n) :
    ringCellStart d i.succ = ringCellStart d i.castSucc+d i.castSucc := by
  rw [ringCellStart_prefix,ringCellStart_prefix]
  unfold finiteGapPrefix
  simp only [Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ,dif_pos (i.isLt.trans_le (Nat.le_succ n))]
  rfl

theorem ringCellStart_snoc_prefix {n : ℕ} (d : Fin (n+1)→ℝ) (t : ℝ) (i : Fin (n+1)) :
    ringCellStart (@Fin.snoc (n+1) (fun _=>ℝ) d t) i.castSucc=ringCellStart d i := by
  rw [ringCellStart_prefix,ringCellStart_prefix]
  unfold finiteGapPrefix
  simp only [Fin.val_castSucc]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k<n+1 := (Finset.mem_range.mp hk).trans i.isLt
  rw [dif_pos (hk'.trans_le (Nat.le_succ _)),dif_pos hk']
  change (@Fin.snoc (n+1) (fun _=>ℝ) d t) (Fin.castSucc (⟨k,hk'⟩ : Fin (n+1)))=d ⟨k,hk'⟩
  rw [Fin.snoc_castSucc]

theorem ringCellStart_snoc_last {n : ℕ} (d : Fin (n+1)→ℝ) (t : ℝ) :
    ringCellStart (@Fin.snoc (n+1) (fun _=>ℝ) d t) (Fin.last (n+1))=(∑ i,d i) := by
  let D := @Fin.snoc (n+1) (fun _=>ℝ) d t
  let R := actualRootedPeriodicClock D 0
  have hs := R.seam (Fin.last (n+1)) (finRotate_last (n:=n+1))
  change ringCellStart D (Fin.last (n+1))+D (Fin.last (n+1))=∑ i,D i at hs
  unfold D at hs
  rw [Fin.sum_univ_castSucc] at hs
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at hs
  exact add_right_cancel hs

/-- The actual next cell starts exactly at the corresponding absolute
jump. This identity is what makes ordinary right-clock samples
compatible with the same source calendar used by the Hamiltonian. -/
theorem absoluteCalendarGaps_start_at_jump (n : ℕ) (β : ℝ) (a : Fin n→ℝ)
    (i : Fin n) : ringCellStart (absoluteCalendarGaps n β a) i.succ=a i := by
  induction n generalizing β with
  | zero => exact Fin.elim0 i
  | succ n hn =>
    refine Fin.lastCases (motive:=fun i=>ringCellStart (absoluteCalendarGaps (n+1) β a) i.succ=a i)
      ?_ (fun j=>?_) i
    · rw [Fin.succ_last,absoluteCalendarGaps,ringCellStart_snoc_last,absoluteCalendarGaps_total]
    · have hj : j.castSucc.succ=j.succ.castSucc := by apply Fin.ext; rfl
      rw [absoluteCalendarGaps,hj,ringCellStart_snoc_prefix]
      exact hn (a (Fin.last n)) (Fin.init a) j

#print axioms absoluteCalendarGaps_start_at_jump
#print axioms absoluteCalendarGaps_pos

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKAbsoluteClockRestrictedCutMeasure


noncomputable section
open Set MeasureTheory Filter

namespace SK.PhysicalRenewal.Mehl

theorem absoluteCalendarSlice_measurable (p q : ℕ) (β τ : ℝ) :
    MeasurableSet (absoluteCalendarSlice p q β τ) := by
  have hs : absoluteCalendarSlice p q β τ =
      strictAbsoluteCalendar (p+q) β ∩
      (⋂ i : Fin p,{a : Fin (p+q)→ℝ | a (i.castAdd q)<τ}) ∩
      (⋂ i : Fin q,{a : Fin (p+q)→ℝ | τ<a (i.natAdd p)}) := by
    ext a
    simp only [absoluteCalendarSlice,Set.mem_ofPred_eq,mem_inter_iff,mem_iInter,and_assoc]
  rw [hs]
  exact ((strictAbsoluteCalendar_measurable _ _).inter
    (MeasurableSet.iInter (fun i=>measurableSet_lt (measurable_pi_apply _) measurable_const))).inter
    (MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply _)))

/-- Physical unrestricted absolute coordinates after joining two
relative clocks. The right clock translates by the actual cut τ. -/
def joinedPhysicalCutClock (p q : ℕ) (τ : ℝ)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) : Fin (p+q)→ℝ :=
  appendAbsoluteClock p q (x.1,fun i=>x.2 i+τ)

theorem joinedPhysicalCutClock_start {p q : ℕ} (τ : ℝ)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) (i : Fin p) :
    joinedPhysicalCutClock p q τ x (i.castAdd q)=x.1 i :=
  appendAbsoluteClock_start _ _ i

theorem joinedPhysicalCutClock_tail {p q : ℕ} (τ : ℝ)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) (i : Fin q) :
    joinedPhysicalCutClock p q τ x (i.natAdd p)=x.2 i+τ :=
  appendAbsoluteClock_tail _ _ i

/-- Full restricted-measure product identity for the actual cut.
Unlike an identity only for the mass of each cut cell, this transports
every finite evaluation or jointly measurable test of the two slabs. -/
theorem joinedPhysicalCutClock_preserves_restricted (p q : ℕ) {β τ : ℝ}
    (hτ : 0≤τ) (hτβ : τ≤β) :
    MeasurePreserving (joinedPhysicalCutClock p q τ)
      (((volume : Measure (Fin p→ℝ)).restrict (strictAbsoluteCalendar p τ)).prod
        ((volume : Measure (Fin q→ℝ)).restrict (strictAbsoluteCalendar q (β-τ))))
      ((volume : Measure (Fin (p+q)→ℝ)).restrict (absoluteCalendarSlice p q β τ)) := by
  let S := strictAbsoluteCalendar p τ
  let T := strictAbsoluteCalendar q (β-τ)
  let sh (y : Fin q→ℝ) := fun i=>y i+τ
  let un (y : Fin q→ℝ) := fun i=>y i-τ
  let U := un ⁻¹' T
  have hu : Measurable un := Measurable.of_eval (fun i=>(measurable_pi_apply i).sub measurable_const)
  have hmU : MeasurableSet U := hu (strictAbsoluteCalendar_measurable q (β-τ))
  have hsh : MeasurePreserving sh (volume : Measure (Fin q→ℝ)) volume := by
    change MeasurePreserving (fun y : Fin q→ℝ => y+(fun _=>τ)) volume volume
    exact measurePreserving_add_right _ _
  have hU : sh ⁻¹' U=T := by
    have h (y : Fin q→ℝ) : un (sh y)=y := by funext i; simp [sh,un]
    ext y
    change un (sh y)∈T ↔ y∈T
    rw [h]
  have hshR := hsh.restrict_preimage hmU
  rw [hU] at hshR
  have hA : appendAbsoluteClock p q ⁻¹' absoluteCalendarSlice p q β τ=S ×ˢ U := by
    ext x
    exact absoluteCalendarSlice_rectangle hτ hτβ x.1 x.2
  have hA' := (appendAbsoluteClock_preserving p q).restrict_preimage
    (absoluteCalendarSlice_measurable p q β τ)
  rw [hA,←Measure.prod_restrict] at hA'
  exact hA'.comp ((MeasurePreserving.id ((volume : Measure (Fin p→ℝ)).restrict S)).prod hshR)

#print axioms joinedPhysicalCutClock_preserves_restricted

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualCalendarCountEvaluation


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- The real clock's cumulative jump count uses the right-hand value at
each jump, as in the source PathP observable. -/
def physicalClockJumpCount {n : ℕ} (d : Fin n→ℝ) (t : ℝ) : ℕ :=
  ∑ i,if d i≤t then 1 else 0

def physicalClockSpinAt {n : ℕ} (s : Bool) (d : Fin n→ℝ) (t : ℝ) : Bool :=
  spinAfter s (physicalClockJumpCount d t)

theorem physicalClockJumpCount_joined {p q : ℕ} (τ t : ℝ)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) :
    physicalClockJumpCount (joinedPhysicalCutClock p q τ x) t =
      physicalClockJumpCount x.1 t+physicalClockJumpCount x.2 (t-τ) := by
  let F (i : Fin (p+q)) := if joinedPhysicalCutClock p q τ x i≤t then (1:ℕ) else 0
  change (∑ i,F i)=_
  rw [←Equiv.sum_comp finSumFinEquiv F,Fintype.sum_sum_type]
  simp only [F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    joinedPhysicalCutClock_start,joinedPhysicalCutClock_tail,←le_sub_iff_add_le,
    physicalClockJumpCount]

theorem physicalClockSpinAt_join_before {p q : ℕ} {τ t : ℝ} (ht : t≤τ)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) (hx : ∀ i,0<x.2 i) (s : Bool) :
    physicalClockSpinAt s (joinedPhysicalCutClock p q τ x) t=physicalClockSpinAt s x.1 t := by
  have h : physicalClockJumpCount x.2 (t-τ)=0 := by
    unfold physicalClockJumpCount
    have hfalse (i : Fin q) : ¬x.2 i≤t-τ := not_le.mpr ((sub_nonpos.mpr ht).trans_lt (hx i))
    simp only [hfalse,if_false,Finset.sum_const_zero]
  unfold physicalClockSpinAt
  rw [physicalClockJumpCount_joined,h,add_zero]

theorem physicalClockSpinAt_join_after {p q : ℕ} {τ t : ℝ} (ht : τ≤t)
    (x : (Fin p→ℝ)×(Fin q→ℝ)) (hx : ∀ i,x.1 i<τ) (s : Bool) :
    physicalClockSpinAt s (joinedPhysicalCutClock p q τ x) t=
      physicalClockSpinAt (spinAfter s p) x.2 (t-τ) := by
  have h : physicalClockJumpCount x.1 t=p := by
    unfold physicalClockJumpCount
    have htrue (i : Fin p) : x.1 i≤t := (hx i).le.trans ht
    simp [htrue]
  unfold physicalClockSpinAt
  rw [physicalClockJumpCount_joined,h,spinAfter_join_exact]

#print axioms physicalClockSpinAt_join_before
#print axioms physicalClockSpinAt_join_after

end SK.PhysicalRenewal.Mehl
