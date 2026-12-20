module

public import SKFreeTilt
public import SKOriginalCountingMixtureLaw
public import SKOriginalCommonRatePRing
public import SKOriginalPinModulus

@[expose] public section



noncomputable section
open Set MeasureTheory Filter Micro Finset
open scoped ENNReal

namespace SK
open PhysicalRenewal.Mehl

/-- Eliminate the singleton site labels of the actual one-spin Dyson tape,
without sorting, truncating, or altering any jump time. -/
def oneTapeTimes : (k : ℕ) → Tape 1 k → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k+1, w => Fin.cons w.2.1 (oneTapeTimes k w.2.2)

theorem one_tapeTimes_measurable (k : ℕ) : Measurable (oneTapeTimes k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst.comp measurable_snd
    · exact ((measurable_pi_apply _).comp ih).comp (measurable_snd.comp measurable_snd)

def one_historyAbsolutePath (p : History 1) : Marked.PathP :=
  physicalAbsoluteClockPath (p.start 0) (oneTapeTimes p.count p.tape)

theorem one_historyAbsolutePath_meas : Measurable one_historyAbsolutePath :=
  histories (fun x k => (physicalAbsoluteClockPath_measurable k (x 0)).comp
    (one_tapeTimes_measurable k))

/-- Intrinsic validity at an arbitrary left endpoint, on the same times. -/
theorem one_valid_iff {k : ℕ} {w : Tape 1 k} {s β : ℝ} :
    valid β s k w ↔ (∀ i, oneTapeTimes k w i ∈ Ioo s β) ∧ StrictMono (oneTapeTimes k w) := by
  induction k generalizing s with
  | zero =>
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ => trivial⟩
  | succ k ih =>
    change Fin 1 × ℝ × Tape 1 k at w
    rcases w with ⟨l,t,v⟩
    change (s<t ∧ t<β ∧ valid β t k v) ↔
      (∀ i, (@Fin.cons k (fun _ => ℝ) t (oneTapeTimes k v)) i ∈ Ioo s β) ∧
        StrictMono ((@Fin.cons k (fun _ => ℝ) t (oneTapeTimes k v)))
    rw [ih]
    constructor
    · rintro ⟨hst,htb,hvt,hmono⟩
      constructor
      · intro i
        refine Fin.cases (⟨hst,htb⟩ : t∈Ioo s β) (fun j => ?_) i
        exact ⟨hst.trans (hvt j).1,(hvt j).2⟩
      · let f : Fin (k+1)→ℝ := Fin.cons t (oneTapeTimes k v)
        change StrictMono f
        intro i j
        refine Fin.cases (motive:=fun i => i<j → f i<f j) ?_ (fun l => ?_) i
        · refine Fin.cases (motive:=fun j => (0:Fin (k+1))<j → f 0<f j)
            (fun hij => (lt_irrefl _ hij).elim) (fun l _ => (hvt l).1) j
        · refine Fin.cases (motive:=fun j => l.succ<j → f l.succ<f j)
            (fun hij => (not_lt_of_ge (Fin.zero_le _) hij).elim) (fun m hij => ?_) j
          change oneTapeTimes k v l < oneTapeTimes k v m
          exact hmono ((Fin.succ_lt_succ_iff (a:=l) (b:=m)).mp hij)
    · rintro ⟨hbox,hmono⟩
      have h0 := hbox 0
      refine ⟨h0.1,h0.2,fun i => ⟨hmono (Fin.succ_pos i),(hbox i.succ).2⟩,
        fun i j hij => hmono ((Fin.succ_lt_succ_iff (a:=i) (b:=j)).mpr hij)⟩

theorem one_valid_zero_iff (β : ℝ) {k : ℕ} (w : Tape 1 k) :
    valid β 0 k w ↔ oneTapeTimes k w ∈ strictAbsoluteCalendar k β :=
  one_valid_iff.trans (strictAbsoluteCalendar_iff _ _ _).symm

private theorem one_flip_bit (i : Fin 1) (x : Cube 1) :
    flip i x 0 = !(x 0) := by
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  simp [Micro.flip]

theorem one_spinAfter_not (s : Bool) (k : ℕ) :
    spinAfter (!s) k = !(spinAfter s k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [spinAfter,ih]

theorem one_finish_bit (x : Cube 1) (k : ℕ) (w : Tape 1 k) :
    finish x k w 0=spinAfter (x 0) k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change Fin 1 × ℝ × Tape 1 k at w
    rcases w with ⟨l,t,v⟩
    change finish (Micro.flip l x) k v 0 = spinAfter (x 0) (k+1)
    rw [ih,one_flip_bit,one_spinAfter_not]
    rfl

theorem one_finish_iff_even (x : Cube 1) (k : ℕ) (w : Tape 1 k) :
    finish x k w = x ↔ Even k := by
  rw [show (finish x k w = x) ↔ finish x k w 0 = x 0 from
    ⟨fun h => congrFun h 0,fun h => funext fun i => by rw [show i=0 from Subsingleton.elim _ _,h]⟩,
    one_finish_bit]
  rcases Nat.even_or_odd k with ⟨m,hm⟩|hOdd
  · have hm' : k=2*m := by omega
    simp [hm',spinAfter_two_mul]
  · rw [spinAfter_odd _ hOdd]
    have hn : ¬Even k := (Nat.not_even_iff_odd.mpr hOdd)
    cases x 0 <;> simp [hn]

/-- Pointwise equality includes the right-hand value at each jump. -/
theorem one_pathAt_bit {k : ℕ} {w : Tape 1 k} {s β : ℝ} (hw : valid β s k w)
    (x : Cube 1) (u : ℝ) :
    pathAt u x k w 0=physicalClockSpinAt (x 0) (oneTapeTimes k w) u := by
  induction k generalizing s x with
  | zero => simp [pathAt,physicalClockSpinAt,physicalClockJumpCount,spinAfter]
  | succ k ih =>
    change Fin 1 × ℝ × Tape 1 k at w
    rcases w with ⟨l,t,v⟩
    change s<t ∧ t<β ∧ valid β t k v at hw
    change (if u<t then x else pathAt u (flip l x) k v) 0 =
      spinAfter (x 0) (physicalClockJumpCount ((@Fin.cons k (fun _ => ℝ) t (oneTapeTimes k v))) u)
    have hc : physicalClockJumpCount ((@Fin.cons k (fun _ => ℝ) t (oneTapeTimes k v))) u =
        (if t≤u then 1 else 0)+physicalClockJumpCount (oneTapeTimes k v) u := by
      simp only [physicalClockJumpCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [hc]
    by_cases h : u<t
    · rw [if_pos h,if_neg (not_le.mpr h),zero_add]
      have ht : ∀ i, ¬oneTapeTimes k v i≤u := fun i =>
        not_le.mpr (h.trans (((one_valid_iff.mp hw.2.2).1 i).1))
      simp [physicalClockJumpCount,ht,spinAfter]
    · rw [if_neg h,if_pos (not_lt.mp h),ih hw.2.2,one_flip_bit]
      unfold physicalClockSpinAt
      rw [one_spinAfter_not,Nat.add_comm]
      rfl

theorem one_historyAbsolutePath_bit_on_valid (p : History 1) (β : ℝ)
    (hp : valid β 0 p.count p.tape) (u : ℝ) :
    spinPath p u 0 = Marked.bitP (one_historyAbsolutePath p) u :=
  one_pathAt_bit hp p.start u

end SK

#print axioms SK.one_historyAbsolutePath_meas
#print axioms SK.one_finish_iff_even
#print axioms SK.one_historyAbsolutePath_bit_on_valid


noncomputable section
open Set MeasureTheory Filter Micro
open scoped ENNReal

namespace SK
open PhysicalRenewal.Mehl

private def boxTime (β : ℝ) : Measure ℝ := volume.restrict (Ioo 0 β)
private def boxClock (β : ℝ) (k : ℕ) : Measure (Fin k→ℝ) := Measure.pi (fun _ => boxTime β)

private instance boxTime_finite (β : ℝ) : IsFiniteMeasure (boxTime β) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private theorem boxClock_cons (β : ℝ) (k : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin k→ℝ) => Fin.cons z.1 z.2)
      ((boxTime β).prod (boxClock β k)) (boxClock β (k+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have h : MeasurePreserving e (boxClock β (k+1)) ((boxTime β).prod (boxClock β k)) :=
    measurePreserving_piFinSuccAbove (fun _ => boxTime β) 0
  have he : (e.symm : ℝ × (Fin k→ℝ) → (Fin (k+1)→ℝ)) =
      fun z => Fin.cons z.1 z.2 := by
    funext z
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero',Equiv.coe_fn_mk]
  rw [← he]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem one_base_tape_boxClock (β : ℝ) (k : ℕ) :
    (baseTape 1 β k).map (oneTapeTimes k) = boxClock β k := by
  induction k with
  | zero =>
    rw [baseTape, Measure.map_dirac' (one_tapeTimes_measurable 0)]
    ext S hS
    by_cases hx : (Fin.elim0 : Fin 0→ℝ)∈S
    · have he : S=univ := eq_univ_of_forall fun y => by simpa [Subsingleton.elim y (Fin.elim0 : Fin 0→ℝ)] using hx
      rw [he]
      simp [boxClock]
    · have he : S=∅ := Set.eq_empty_iff_forall_notMem.mpr fun y => by
        simpa [Subsingleton.elim y (Fin.elim0 : Fin 0→ℝ)] using hx
      rw [he]
      simp
  | succ k ih =>
    let A : Measure (Fin 1) := Measure.count
    let B := (boxTime β).prod (baseTape 1 β k)
    let T := Prod.map (id : ℝ→ℝ) (oneTapeTimes k)
    let C := fun z : ℝ × (Fin k→ℝ) => @Fin.cons k (fun _ => ℝ) z.1 z.2
    have : IsProbabilityMeasure A := by
      rw [show A = Measure.dirac (0:Fin 1) from Subsingleton.count_eq_dirac 0]
      infer_instance
    have hB : B.map T = (boxTime β).prod (boxClock β k) := by
      rw [show T=Prod.map (id : ℝ→ℝ) (oneTapeTimes k) from rfl,
        ← Measure.map_prod_map _ _ measurable_id (one_tapeTimes_measurable k),
        Measure.map_id,ih]
    have hm : Measurable T := measurable_id.prodMap (one_tapeTimes_measurable k)
    have hC : MeasurePreserving C ((boxTime β).prod (boxClock β k)) (boxClock β (k+1)) :=
      boxClock_cons β k
    change (A.prod B).map ((C ∘ T) ∘ Prod.snd) = _
    rw [← Measure.map_map (hC.measurable.comp hm) measurable_snd,
      (measurePreserving_snd (μ:=A) (ν:=B)).map_eq,← Measure.map_map hC.measurable hm,
      hB,hC.map_eq]

/-- Exact Lebesgue measure on the chronological absolute simplex, with
the original restrictions and the singleton site label both accounted for. -/
theorem one_baseTape_valid_map_calendar (β : ℝ) (k : ℕ) :
    ((baseTape 1 β k).restrict {w | valid β 0 k w}).map (oneTapeTimes k) =
      (volume : Measure (Fin k→ℝ)).restrict (strictAbsoluteCalendar k β) := by
  let S := strictAbsoluteCalendar k β
  let B := (Set.univ : Set (Fin k)).pi (fun _ => Set.Ioo (0:ℝ) β)
  have hS : MeasurableSet S := strictAbsoluteCalendar_measurable _ _
  have hSB : S⊆B := fun _ hx => fun i _ => ((strictAbsoluteCalendar_iff _ _ _).mp hx).1 i
  have hV : {w : Tape 1 k | valid β 0 k w} = oneTapeTimes k ⁻¹' S :=
    Set.ext fun w => one_valid_zero_iff β w
  have hB : (volume : Measure (Fin k→ℝ)).restrict B = boxClock β k := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (μ:=(fun _ : Fin k => (volume : Measure ℝ))) (fun _ => Set.Ioo (0:ℝ) β)
  rw [hV,← Measure.restrict_map (one_tapeTimes_measurable k) hS,one_base_tape_boxClock,
    ← hB,Measure.restrict_restrict hS,inter_eq_left.mpr hSB]

private theorem one_valid_set_meas (β : ℝ) (k : ℕ) :
    MeasurableSet {w : Tape 1 k | valid β 0 k w} := by
  have hV : {w : Tape 1 k | valid β 0 k w} = oneTapeTimes k ⁻¹' strictAbsoluteCalendar k β :=
    Set.ext fun w => one_valid_zero_iff β w
  rw [hV]
  exact (one_tapeTimes_measurable k) (strictAbsoluteCalendar_measurable k β)

theorem one_free_batch_map_absolutePath (Γ β : ℝ) (x : Cube 1) (k : ℕ) :
    (batch (0:Cube 1→ℝ) Γ β x k).map one_historyAbsolutePath =
      (if Even k then ENNReal.ofReal (Γ^k) else 0) •
      ((volume : Measure (Fin k→ℝ)).restrict (strictAbsoluteCalendar k β)).map
        (physicalAbsoluteClockPath (x 0)) := by
  let V : Set (Tape 1 k) := {w | valid β 0 k w}
  let c : ℝ≥0∞ := if Even k then ENNReal.ofReal (Γ^k) else 0
  have hcl : closedWeight (0:Cube 1→ℝ) Γ β x k = V.indicator (fun _ => c) := by
    funext w
    by_cases h : valid β 0 k w
    · rw [Set.indicator_of_mem (show w∈V from h),closedWeight]
      by_cases e : Even k
      · rw [if_pos ((one_finish_iff_even _ _ _).mpr e),density_formula _ h]
        simp [c,e]
      · rw [if_neg (fun f => e ((one_finish_iff_even _ _ _).mp f))]
        simp [c,e]
    · rw [Set.indicator_of_notMem (show w∉V from h),closedWeight,density_support _ h]
      simp
  rw [batch,Measure.map_map one_historyAbsolutePath_meas (measurable_record x k),hcl,
    withDensity_indicator (one_valid_set_meas β k),withDensity_const,
    Measure.map_smul _ (one_historyAbsolutePath_meas.comp (measurable_record x k)).aemeasurable,
    show one_historyAbsolutePath ∘ record x k = physicalAbsoluteClockPath (x 0) ∘ oneTapeTimes k from rfl,
    ← Measure.map_map (physicalAbsoluteClockPath_measurable k (x 0)) (one_tapeTimes_measurable k),
    one_baseTape_valid_map_calendar]

end SK
#print axioms SK.one_baseTape_valid_map_calendar
#print axioms SK.one_free_batch_map_absolutePath


noncomputable section
open Set MeasureTheory Filter Micro
open scoped ENNReal BigOperators

namespace SK
open PhysicalRenewal.Mehl

private def oneStartEquiv : Cube 1 ≃ Bool where
  toFun x := x 0
  invFun s := fun _ => s
  left_inv x := funext (fun i => congrArg x (Subsingleton.elim (0:Fin 1) i))
  right_inv _ := rfl

def absoluteCalendarLayer (Γ β : ℝ) (s : Bool) (k : ℕ) : Measure Marked.PathP :=
  (if Even k then ENNReal.ofReal (Γ^k) else 0) •
    ((volume : Measure (Fin k→ℝ)).restrict (strictAbsoluteCalendar k β)).map
      (physicalAbsoluteClockPath s)

private theorem one_smul_sum {ι Ω : Type*} [MeasurableSpace Ω] (c : ℝ≥0∞)
    (M : ι → Measure Ω) : c • Measure.sum M = Measure.sum (fun i => c • M i) := by
  ext S hS
  simp only [Measure.smul_apply,Measure.sum_apply _ hS,smul_eq_mul,ENNReal.tsum_mul_left]

theorem one_loopMass_map_absolutePath (Γ β : ℝ) :
    (loopMass (0:Cube 1→ℝ) Γ β).map one_historyAbsolutePath =
      Measure.sum (fun s : Bool => Measure.sum (absoluteCalendarLayer Γ β s)) := by
  unfold loopMass fromStart
  rw [Measure.map_sum one_historyAbsolutePath_meas.aemeasurable]
  simp_rw [Measure.map_sum one_historyAbsolutePath_meas.aemeasurable,one_free_batch_map_absolutePath]
  ext S hS
  simp only [Measure.sum_apply _ hS]
  exact oneStartEquiv.tsum_eq (fun s : Bool => ∑' k, absoluteCalendarLayer Γ β s k S)

private theorem one_abs_closed_iff {k : ℕ} {β : ℝ} {d : Fin k→ℝ}
    (hd : d∈strictAbsoluteCalendar k β) (s : Bool) :
    physicalAbsoluteClockPath s d ∈ originalPhysicalLoopEvent β ↔ Even k := by
  change Marked.bitP (physicalAbsoluteClockPath s d) 0 =
    Marked.bitP (physicalAbsoluteClockPath s d) β ↔ _
  rw [physicalAbsoluteClockPath_initial s d hd,physicalAbsoluteClockPath_final s d hd]
  rcases Nat.even_or_odd k with ⟨m,hm⟩|ho
  · have hm' : k=2*m := by omega
    simp [hm',spinAfter_two_mul]
  · rw [spinAfter_odd _ ho]
    have hn : ¬Even k := Nat.not_even_iff_odd.mpr ho
    cases s <;> simp [hn]

/-- Restrict the original Poisson calendar by exactly the closing event.
There is no renormalization of the valid times, and the coefficient
exp(-Γβ) is constant across its actual even layers. -/
theorem one_original_fixed_clock_restrict (Γ β : ℝ) (s : Bool) :
    (originalFixedSpinClockMeasure Γ β s).restrict (originalPhysicalLoopEvent β) =
      ENNReal.ofReal (Real.exp (-Γ*β)) • Measure.sum (absoluteCalendarLayer Γ β s) := by
  let L := originalPhysicalLoopEvent β
  have hL : MeasurableSet L := originalPhysicalLoopEvent_measurable β
  unfold originalFixedSpinClockMeasure
  rw [Measure.restrict_sum _ hL,one_smul_sum]
  apply congrArg Measure.sum
  funext k
  let S := strictAbsoluteCalendar k β
  let F := physicalAbsoluteClockPath (n:=k) s
  have hm : Measurable F := physicalAbsoluteClockPath_measurable k s
  have hV : MeasurableSet (F ⁻¹' L) := hm hL
  rw [Measure.restrict_smul,Measure.restrict_map hm hL,Measure.restrict_restrict hV]
  by_cases he : Even k
  · have hI : (F ⁻¹' L) ∩ S = S :=
      inter_eq_right.mpr (fun _ hd => (one_abs_closed_iff hd s).mpr he)
    rw [hI]
    unfold absoluteCalendarLayer
    rw [if_pos he,smul_smul,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  · have hI : (F ⁻¹' L) ∩ S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hd => he ((one_abs_closed_iff hd.2 s).mp hd.1))
    unfold absoluteCalendarLayer
    rw [hI,Measure.restrict_empty,Measure.map_zero,smul_zero,if_neg he,zero_smul,smul_zero]

theorem one_fair_clock_restrict_loopMass (Γ β : ℝ) :
    (originalFairClockMeasure Γ β).restrict (originalPhysicalLoopEvent β) =
      ((2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-Γ*β))) •
        (loopMass (0:Cube 1→ℝ) Γ β).map one_historyAbsolutePath := by
  rw [originalFairClockMeasure,Measure.restrict_smul,Measure.restrict_add,
    one_original_fixed_clock_restrict Γ β false,one_original_fixed_clock_restrict Γ β true,
    one_loopMass_map_absolutePath,← smul_add,smul_smul]
  congr 1
  ext S hS
  simp only [Measure.sum_apply _ hS,tsum_fintype, Fintype.sum_bool,Measure.add_apply]
  exact add_comm _ _

/-- The exact normalized original one-spin Dyson loop and the original
absolute chronological loop are the same physical bit-path measure.
The Dyson factor is (2 * cosh (β*Γ))⁻¹; the Poisson factor cancels
only after restricting the exact endpoint equality. -/
theorem free_one_map_absolutePath {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) :
    (freeLoops 1 Γ β).map one_historyAbsolutePath = originalUncenteredLoopPrior Γ β := by
  let M := (loopMass (0:Cube 1→ℝ) Γ β).map one_historyAbsolutePath
  let a := ENNReal.ofReal ((2*Real.cosh (β*Γ))⁻¹)
  let b := (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-Γ*β))
  have hb : b≠0 := by
    exact mul_ne_zero (by simp) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hbt : b≠⊤ := by
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hDyson : (freeLoops 1 Γ β).map one_historyAbsolutePath = a • M := by
    rw [freeLoops,gibbsLoops,free_partition,pow_one,Measure.map_smul _ one_historyAbsolutePath_meas.aemeasurable]
  have hPoisson : (originalFairClockMeasure Γ β).restrict (originalPhysicalLoopEvent β) = b • M :=
    one_fair_clock_restrict_loopMass Γ β
  have := free_prob hΓ hβ 1
  have h1 : a * M univ = 1 := by
    rw [← smul_eq_mul,← Measure.smul_apply,← hDyson,Measure.map_apply one_historyAbsolutePath_meas
      MeasurableSet.univ,Set.preimage_univ,measure_univ]
  have hbM : (originalFairClockMeasure Γ β) (originalPhysicalLoopEvent β) = b * M univ := by
    rw [← Measure.restrict_apply_univ, hPoisson,Measure.smul_apply,smul_eq_mul]
  have hc : ((b*M univ)⁻¹)*b = a := by
    have hEq : a*b⁻¹ * (b*M univ) = 1 := by
      calc
        _ = a * ((b⁻¹*b)*M univ) := by ac_rfl
        _ = 1 := by rw [ENNReal.inv_mul_cancel hb hbt,one_mul,h1]
    rw [← ENNReal.eq_inv_of_mul_eq_one_left hEq, mul_assoc, ENNReal.inv_mul_cancel hb hbt,mul_one]
  rw [hDyson,originalUncenteredLoopPrior,hbM,hPoisson,smul_smul,hc]

/-- SK and Marked choose opposite physical signs for the same Bool;
this global choice cancels in every original diagonal product. -/
theorem free_one_absolutePath_sign_ae (Γ β : ℝ) :
    ∀ᵐ p ∂freeLoops 1 Γ β, ∀ t : ℝ, spin p 0 t = -Marked.signP (one_historyAbsolutePath p) t := by
  filter_upwards [original_valid_tapes_ae (0 : Cube 1→ℝ) Γ β] with p hp
  intro t
  have h := one_historyAbsolutePath_bit_on_valid p β hp t
  change (if spinPath p t 0 then (-1:ℝ) else 1) =
    -(if Marked.bitP (one_historyAbsolutePath p) t then (1:ℝ) else -1)
  rw [h]
  cases Marked.bitP (one_historyAbsolutePath p) t <;> norm_num

theorem free_one_absolutePath_pair_ae (Γ β : ℝ) :
    ∀ᵐ p ∂freeLoops 1 Γ β, ∀ t u : ℝ, spin p 0 t * spin p 0 u =
      Marked.signP (one_historyAbsolutePath p) t * Marked.signP (one_historyAbsolutePath p) u := by
  filter_upwards [free_one_absolutePath_sign_ae Γ β] with p hp
  intro t u
  rw [hp t,hp u,neg_mul_neg]

end SK

#print axioms SK.free_one_map_absolutePath
#print axioms SK.free_one_absolutePath_sign_ae
#print axioms SK.free_one_absolutePath_pair_ae
