module

public import SKVolterraIteration
public import SKMehlerTraceCalendar
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section


-- SOURCE SEGMENT SKOrderedCalendarIntegral


noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology

namespace SK.PhysicalRenewal.Mehl
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal ordered calendar Bochner integral in its physical gap
coordinates. Each recursive new endpoint adds exactly t-s. -/
def gapCalendarIntegral : (n : ℕ)→ℝ→((Fin (n+1)→ℝ)→E)→E
  | 0,t,f => f (fun _ => t)
  | n+1,t,f => ∫ s in 0..t, gapCalendarIntegral n s (fun d => f (Fin.snoc d (t-s)))

theorem continuous_append_gap {P : Type u} [TopologicalSpace P] {n : ℕ}
    {d : P→Fin (n+1)→ℝ} {a : P→ℝ} (hd : Continuous d) (ha : Continuous a) :
    Continuous (fun x => @Fin.snoc (n+1) (fun _ => ℝ) (d x) (a x)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using ha
  · simpa only [Fin.snoc_castSucc] using (continuous_pi_iff.mp hd j)

theorem continuous_gapCalendarIntegral {P : Type u} [TopologicalSpace P]
    (n : ℕ) {f : P→(Fin (n+1)→ℝ)→E} {t : P→ℝ}
    (hf : Continuous (Function.uncurry f)) (ht : Continuous t) :
    Continuous (fun x => gapCalendarIntegral n (t x) (f x)) := by
  induction n generalizing P with
  | zero =>
    change Continuous (fun x => Function.uncurry f (x,fun _ => t x))
    exact hf.comp (continuous_id.prodMk (continuous_pi (fun _ => ht)))
  | succ n hn =>
    let g (x : P×ℝ) (d : Fin (n+1)→ℝ) := f x.1 (Fin.snoc d (t x.1-x.2))
    have hg : Continuous (Function.uncurry g) := by
      change Continuous (Function.uncurry f ∘ fun p : (P×ℝ)×(Fin (n+1)→ℝ) =>
        (p.1.1,@Fin.snoc (n+1) (fun _ => ℝ) p.2 (t p.1.1-p.1.2)))
      exact hf.comp ((continuous_fst.fst).prodMk
        (continuous_append_gap continuous_snd ((ht.comp continuous_fst.fst).sub continuous_fst.snd)))
    have hI := hn hg (continuous_snd : Continuous (fun x : P×ℝ => x.2))
    change Continuous (fun x => ∫ s in 0..t x,
      gapCalendarIntegral n s (g (x,s)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hI ht

theorem continuous_fixed_gapFamily (n : ℕ) {f : (Fin (n+1+1)→ℝ)→E}
    (hf : Continuous f) (t : ℝ) :
    Continuous (fun s => gapCalendarIntegral n s (fun d => f (Fin.snoc d (t-s)))) := by
  apply continuous_gapCalendarIntegral n _ continuous_id
  change Continuous (f ∘ fun p : ℝ×(Fin (n+1)→ℝ) =>
    @Fin.snoc (n+1) (fun _=>ℝ) p.2 (t-p.1))
  exact hf.comp (continuous_append_gap continuous_snd (continuous_const.sub continuous_fst))

/-- True uniform simplex majorant with the exact ordered volume. Every
retained vector is tested only on gap lists summing to the actual clock. -/
theorem gapCalendarIntegral_bound [CompleteSpace E] (n : ℕ) {t M : ℝ}
    (ht : 0≤t) (_hM : 0≤M) {f : (Fin (n+1)→ℝ)→E} (hf : Continuous f)
    (hF : ∀ d, (∀ i,0≤d i) → (∑ i,d i)=t → ‖f d‖≤M) :
    ‖gapCalendarIntegral n t f‖≤M*orderedVolume n t := by
  induction n generalizing t with
  | zero =>
      simp only [gapCalendarIntegral,orderedVolume,mul_one]
      exact hF (fun _ => t) (fun _ => ht) (by simp)
  | succ n hn =>
    have hC := continuous_fixed_gapFamily n hf t
    have hP (s : ℝ) (hs : s∈Icc 0 t) :
        ‖gapCalendarIntegral n s (fun d => f (Fin.snoc d (t-s)))‖ ≤ M*orderedVolume n s := by
      apply hn hs.1
      · exact hf.comp (continuous_append_gap continuous_id continuous_const)
      · intro d hd hsum
        apply hF
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using sub_nonneg.mpr hs.2
          · simpa only [Fin.snoc_castSucc] using hd j
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc,Fin.snoc_last]
          rw [hsum]
          ring
    have hVol : Continuous (orderedVolume n) := by
      rw [show orderedVolume n = (fun s : ℝ => s^n/(n.factorial:ℝ)) from funext (orderedVolume_factorial n)]
      exact (continuous_id.pow n).div_const _
    calc
      _ ≤ ∫ s in 0..t, ‖gapCalendarIntegral n s (fun d => f (Fin.snoc d (t-s)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in 0..t, M*orderedVolume n s :=
        intervalIntegral.integral_mono_on ht (hC.norm.intervalIntegrable _ _)
          ((continuous_const.mul hVol).intervalIntegrable _ _) hP
      _ = _ := by rw [intervalIntegral.integral_const_mul,orderedVolume]

#print axioms continuous_gapCalendarIntegral
#print axioms gapCalendarIntegral_bound
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKStrongGapCalendar


noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SK.PhysicalRenewal.Mehl
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A literal deterministic word at an actual finite gap list, with
the last gap acting after every earlier flip. -/
def gapWord (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (x : E) :
    (n : ℕ)→(Fin (n+1)→ℝ)→E
  | 0,d => D (d 0) x
  | n+1,d => D (d (Fin.last (n+1))) (B (gapWord D B x n (fun i => d i.castSucc)))

omit [CompleteSpace E] in
theorem gapWord_snoc (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (x : E)
    (n : ℕ) (d : Fin (n+1)→ℝ) (a : ℝ) :
    gapWord D B x (n+1) (Fin.snoc d a)=D a (B (gapWord D B x n d)) := by
  rw [gapWord,Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

omit [CompleteSpace E] in
theorem gapWord_continuous {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hLoc : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤K) (x : E) (n : ℕ) :
    Continuous (gapWord D B x n) := by
  induction n with
  | zero => exact (hD x).comp (continuous_apply 0)
  | succ n hn =>
    let g (d : Fin (n+1+1)→ℝ) := d (Fin.last (n+1))
    let v (d : Fin (n+1+1)→ℝ) := B (gapWord D B x n (fun i => d i.castSucc))
    have hg : Continuous g := continuous_apply _
    have hv : Continuous v := B.continuous.comp (hn.comp (continuous_pi fun _ => continuous_apply _))
    change Continuous (fun d => D (g d) (v d))
    rw [continuous_iff_continuousAt]
    intro d
    obtain ⟨M,hM⟩ := hLoc (g d)
    exact strong_eval_tendsto (hg.continuousAt.eventually hM)
      (fun y => ((hD y).comp hg).continuousAt) hv.continuousAt

/-- The true nested calendar commutes with bounded linear evaluation,
including signed observables of the same strong Hilbert word. -/
theorem gapCalendarIntegral_mapL (n : ℕ) (t : ℝ) (L : E→L[ℝ] F)
    {f : (Fin (n+1)→ℝ)→E} (hf : Continuous f) :
    L (gapCalendarIntegral n t f)=gapCalendarIntegral n t (L ∘ f) := by
  induction n generalizing t with
  | zero => rfl
  | succ n hn =>
    have hc := continuous_fixed_gapFamily n hf t
    rw [gapCalendarIntegral,gapCalendarIntegral,←L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    exact hn s (hf.comp (continuous_append_gap continuous_id continuous_const))

/-- The operator word at concrete finite physical gaps integrates to the
actual strong ordered Dyson word. This is the exact bridge to the
convergent original coupled state expansion, not just equal formal
polynomial coefficients. -/
theorem gapCalendarIntegral_eq_dyson {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hLoc : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤K) (x : E) (n : ℕ) (t : ℝ) :
    gapCalendarIntegral n t (gapWord D B x n)=dysonWord D B x n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n hn =>
    rw [gapCalendarIntegral,dysonWord]
    apply intervalIntegral.integral_congr
    intro s _
    change gapCalendarIntegral n s (fun d => gapWord D B x (n+1) (Fin.snoc d (t-s))) =
      D (t-s) (B (dysonWord D B x n s))
    simp_rw [gapWord_snoc]
    change gapCalendarIntegral n s (((D (t-s)).comp B) ∘ gapWord D B x n) =
      ((D (t-s)).comp B) (dysonWord D B x n s)
    rw [←gapCalendarIntegral_mapL n s ((D (t-s)).comp B)
      (gapWord_continuous (B:=B) hD hLoc x n),hn]

#print axioms gapCalendarIntegral_eq_dyson
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKGapCalendarMajorant


noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E]

/-- A uniform estimate along positive physical calendars extends to
degenerate endpoints by an actual clock-preserving interior
approximation, not by assuming positive gaps at the boundary. -/
theorem continuous_clock_bound_on_closed_gaps (n : ℕ) {β M : ℝ}
    (hβ : 0<β) {f : (Fin (n+1)→ℝ)→E} (hf : Continuous f)
    (hp : ∀ d, (∀ i,0<d i) → (∑ i,d i)=β → ‖f d‖≤M)
    (d : Fin (n+1)→ℝ) (hd : ∀i,0≤d i) (hsum : (∑ i,d i)=β) :
    ‖f d‖≤M := by
  let w : ℝ := β/(n+1:ℕ)
  have hw : 0<w := div_pos hβ (by positivity)
  let e (s : ℝ) (i : Fin (n+1)) := (1-s)*d i+s*w
  have he : Continuous e := continuous_pi fun i => by
    unfold e
    fun_prop
  have he0 : e 0=d := by funext i; simp [e]
  have ht : Tendsto (fun s => ‖f (e s)‖) (𝓝[>] (0:ℝ)) (𝓝 (‖f d‖)) := by
    have h : Tendsto (fun s => ‖f (e s)‖) (𝓝[>] (0:ℝ)) (𝓝 (‖f (e 0)‖)) :=
      ((hf.comp he).norm.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_apply,he0] using h
  apply le_of_tendsto ht
  have H₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  have H₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, s<1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [H₁,H₂] with s hs₁ hs₂
  apply hp
  · intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₂.le) (hd i)) (mul_pos hs₁ hw)
  · unfold e w
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

/-- Literal calendar integration is additive on continuous real integrands.
This finite linearity does not assume an interchange of an infinite trace. -/
theorem gapCalendarIntegral_add_real (n : ℕ) (t : ℝ) {f g : (Fin (n+1)→ℝ)→ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    gapCalendarIntegral n t (fun d => f d+g d) = gapCalendarIntegral n t f+gapCalendarIntegral n t g := by
  induction n generalizing t with
  | zero => rfl
  | succ n hn =>
    have hc₁ := continuous_fixed_gapFamily n hf t
    have hc₂ := continuous_fixed_gapFamily n hg t
    simp only [gapCalendarIntegral]
    rw [←intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    have hx := continuous_append_gap (d:=fun d : Fin (n+1)→ℝ => d)
      (a:=fun _ : Fin (n+1)→ℝ => t-s) continuous_id continuous_const
    exact hn s (hf.comp hx) (hg.comp hx)

theorem gapCalendarIntegral_zero_real (n : ℕ) (t : ℝ) :
    gapCalendarIntegral n t (fun _ => (0:ℝ))=0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n hn => simp_rw [gapCalendarIntegral,hn,intervalIntegral.integral_zero]

theorem gapCalendarIntegral_finset_sum {I : Type*} (s : Finset I) (n : ℕ) (t : ℝ)
    (f : I→(Fin (n+1)→ℝ)→ℝ) (hf : ∀ i∈s, Continuous (f i)) :
    gapCalendarIntegral n t (fun d => ∑ i∈s,f i d) = ∑ i∈s,gapCalendarIntegral n t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gapCalendarIntegral_zero_real n t
  | @insert i s hi ih =>
    have hci := hf i (Finset.mem_insert_self _ _)
    have hcs : ∀ j∈s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [gapCalendarIntegral_add_real n t hci (continuous_finsetSum _ hcs),ih hcs]

#print axioms continuous_clock_bound_on_closed_gaps
#print axioms gapCalendarIntegral_finset_sum
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKGapTraceInterchange


noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology ENNReal

namespace SK.PhysicalRenewal.Mehl

private theorem finite_signed_clock_bound {I : Type*} {n : ℕ} (s : Finset I)
    (f : I→(Fin (n+1)→ℝ)→ℝ) (a : I→ℝ) (ha : ∀ i, |a i|≤1)
    {d : Fin (n+1)→ℝ} {M : ℝ} (hM : 0≤M)
    (h : (∑' i,ENNReal.ofReal |f i d|)≤ENNReal.ofReal M) :
    ‖∑ i∈s,a i*f i d‖≤M := by
  have hfin : (∑ i∈s,|f i d|)≤M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f i d))]
    exact (ENNReal.sum_le_tsum s).trans h
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ i∈s,|a i*f i d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈s,|f i d| := Finset.sum_le_sum
      (fun i _ => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ha i))
    _ ≤ M := hfin

theorem finite_clock_sum_norm_le {I : Type*} {n : ℕ} (s : Finset I)
    (f : I→(Fin (n+1)→ℝ)→ℝ) {d : Fin (n+1)→ℝ} {M : ℝ} (hM : 0≤M)
    (h : (∑' i,ENNReal.ofReal |f i d|)≤ENNReal.ofReal M) :
    ‖∑ i∈s,f i d‖≤M := by
  simpa only [one_mul] using finite_signed_clock_bound s f (fun _=>1) (by simp) hM h

/-- The countable absolute basis sum of the actual ordered integrals has
the same pointwise bound times the exact ordered simplex volume. The
finite sums are tested with the signs of their already integrated values;
the bound is not an assumed trace interchange. -/
theorem gapCalendarIntegral_absolute_sum {I : Type*} (n : ℕ) {β M : ℝ}
    (hβ : 0<β) (hM : 0≤M) (f : I→(Fin (n+1)→ℝ)→ℝ)
    (hf : ∀ i, Continuous (f i))
    (h : ∀ d, (∀ i,0<d i) → (∑ i,d i)=β →
      (∑' i,ENNReal.ofReal |f i d|)≤ENNReal.ofReal M) :
    (∑' i,ENNReal.ofReal |gapCalendarIntegral n β (f i)|)≤
      ENNReal.ofReal (M*orderedVolume n β) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let a (i : I) := if 0≤gapCalendarIntegral n β (f i) then (1:ℝ) else -1
  have ha (i : I) : |a i|≤1 := by unfold a; split <;> norm_num
  let F (d : Fin (n+1)→ℝ) := ∑ i∈s,a i*f i d
  have hc : ∀ i, Continuous (fun d => a i*f i d) :=
    fun i => continuous_const.mul (hf i)
  have hF : Continuous F := continuous_finsetSum _ (fun i _ => hc i)
  have hB := gapCalendarIntegral_bound n hβ.le hM hF
    (continuous_clock_bound_on_closed_gaps n hβ hF
      (fun d hd hs => finite_signed_clock_bound s f a ha hM (h d hd hs)))
  have hlin (i : I) : gapCalendarIntegral n β (fun d => a i*f i d) =
      |gapCalendarIntegral n β (f i)| := by
    let L : ℝ→L[ℝ] ℝ := a i • ContinuousLinearMap.id ℝ ℝ
    change gapCalendarIntegral n β (L ∘ f i) = _
    rw [←gapCalendarIntegral_mapL n β L (hf i)]
    change a i*gapCalendarIntegral n β (f i)=_
    unfold a
    split
    · rw [one_mul,abs_of_nonneg ‹_›]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]
  have he : gapCalendarIntegral n β F=∑ i∈s,|gapCalendarIntegral n β (f i)| := by
    change gapCalendarIntegral n β (fun d => ∑ i∈s,a i*f i d)=_
    rw [gapCalendarIntegral_finset_sum s n β (fun i d => a i*f i d) (fun i _ => hc i)]
    simp only [hlin]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (gapCalendarIntegral n β (f i)))]
  apply ENNReal.ofReal_le_ofReal
  rw [he,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hB
  exact hB

private theorem orderedVolume_continuous (n : ℕ) : Continuous (orderedVolume n) := by
  rw [show orderedVolume n = (fun s : ℝ => s^n/(n.factorial:ℝ)) from funext (orderedVolume_factorial n)]
  exact (continuous_id.pow n).div_const _

/-- Dominated convergence on the true ordered simplex. An endpoint can
have zero gap only on a null face, so convergence is needed precisely for
positive gap lists; each continuous approximant carries the boundary
bound by continuous extension. -/
theorem gapCalendarIntegral_tendsto {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (n : ℕ) {β M : ℝ} (hβ : 0<β) (hM : 0≤M)
    (F : I→(Fin (n+1)→ℝ)→ℝ) (f : (Fin (n+1)→ℝ)→ℝ)
    (hF : ∀ i, Continuous (F i))
    (hb : ∀ i d, (∀ j,0<d j) → (∑ j,d j)=β → ‖F i d‖≤M)
    (ht : ∀ d, (∀ j,0<d j) → (∑ j,d j)=β →
      Tendsto (fun i => F i d) l (𝓝 (f d))) :
    Tendsto (fun i => gapCalendarIntegral n β (F i)) l (𝓝 (gapCalendarIntegral n β f)) := by
  induction n generalizing β with
  | zero =>
    exact ht (fun _ => β) (fun _ => hβ) (by simp)
  | succ n hn =>
    let G (i : I) (s : ℝ) := gapCalendarIntegral n s (fun d => F i (Fin.snoc d (β-s)))
    let g (s : ℝ) := gapCalendarIntegral n s (fun d => f (Fin.snoc d (β-s)))
    let μ := volume.restrict (Ioo 0 β)
    have hG (i : I) : Continuous (G i) := continuous_fixed_gapFamily n (hF i) β
    have hc (i : I) (s : ℝ) :
        Continuous (fun d : Fin (n+1)→ℝ => F i (Fin.snoc d (β-s))) :=
      (hF i).comp (continuous_append_gap continuous_id continuous_const)
    have hp (s : ℝ) (hs : s∈Ioo 0 β) (d : Fin (n+1)→ℝ)
        (hd : ∀ j,0<d j) (hsum : (∑ j,d j)=s) :
        (∀ j,0<(@Fin.snoc (n+1) (fun _ => ℝ) d (β-s)) j) ∧
          (∑ j,(@Fin.snoc (n+1) (fun _ => ℝ) d (β-s)) j)=β := by
      constructor
      · intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa only [Fin.snoc_last] using sub_pos.mpr hs.2
        · simpa only [Fin.snoc_castSucc] using hd k
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc,Fin.snoc_last,hsum]
        ring
    have hmeasure : ∀ᵐ s ∂μ, s∈Ioo 0 β :=
      ae_restrict_mem measurableSet_Ioo
    have htendsto : Tendsto (fun i => ∫ s,G i s ∂μ) l (𝓝 (∫ s,g s ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun s => M*orderedVolume n s)
      · exact Eventually.of_forall (fun i => (hG i).aestronglyMeasurable)
      · refine Eventually.of_forall (fun i => ?_)
        filter_upwards [hmeasure] with s hs
        apply gapCalendarIntegral_bound n hs.1.le hM (hc i s)
        exact continuous_clock_bound_on_closed_gaps n hs.1 (hc i s)
          (fun d hd hsum => hb i _ (hp s hs d hd hsum).1 (hp s hs d hd hsum).2)
      · exact ((continuous_const.mul (orderedVolume_continuous n)).intervalIntegrable 0 β).1.mono_set Ioo_subset_Ioc_self
      · filter_upwards [hmeasure] with s hs
        apply hn hs.1 (fun i d => F i (Fin.snoc d (β-s))) (fun d => f (Fin.snoc d (β-s))) (fun i => hc i s)
        · intro i d hd hsum
          exact hb i _ (hp s hs d hd hsum).1 (hp s hs d hd hsum).2
        · intro d hd hsum
          exact ht _ (hp s hs d hd hsum).1 (hp s hs d hd hsum).2
    simpa only [gapCalendarIntegral,intervalIntegral.integral_of_le hβ.le,integral_Ioc_eq_integral_Ioo,μ,G,g] using htendsto

#print axioms gapCalendarIntegral_absolute_sum
#print axioms gapCalendarIntegral_tendsto
end SK.PhysicalRenewal.Mehl
