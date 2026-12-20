module

public import SKOriginalCalendarAbsoluteBound
public import SKOriginalFockSeries
public import SKOriginalThermalTrace
public import SKExactOrderedTraceInfrastructure
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import SKOriginalCalendarClosedTrace

@[expose] public section


-- SOURCE SEGMENT SKOriginalGapWord


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J] [DecidableEq J]

def originalDiagonalOrbit {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    ℝ→SKFock.Fock J→L[ℝ] SKFock.Fock J :=
  spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)

omit [DecidableEq J] in
theorem diagonalElastic_nonneg {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    0≤physicalElastic Ω g :=
  Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le)

omit [DecidableEq J] in
theorem originalDiagonalOrbit_continuous {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (x : SKFock.Fock J) : Continuous (fun t => originalDiagonalOrbit hΩ g t x) :=
  spectralOrbit_continuous _ _ (diagonalElastic_nonneg hΩ g) _ x

omit [DecidableEq J] in
theorem originalDiagonalOrbit_norm {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (t : ℝ) :
    ‖originalDiagonalOrbit hΩ g t‖≤Real.exp (max t 0*physicalElastic Ω g) :=
  realSpectralHeat_norm_le _ _ (drivenEigenvalue_lower hΩ g) (le_max_right t 0)

omit [DecidableEq J] in
theorem originalDiagonalOrbit_loc {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (t : ℝ) :
    ∃ M : ℝ,∀ᶠ s in 𝓝 t,‖originalDiagonalOrbit hΩ g s‖≤M := by
  refine ⟨Real.exp ((max t 0+1)*physicalElastic Ω g),?_⟩
  have hm : t < max t 0+1 := by have := le_max_left t (0:ℝ); linarith
  filter_upwards [gt_mem_nhds hm] with s hs
  refine (originalDiagonalOrbit_norm hΩ g s).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right
    (max_le hs.le (by have := le_max_right t (0:ℝ); linarith)) (diagonalElastic_nonneg hΩ g)

def originalGapWord {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (x : SKFock.Fock J) (n : ℕ) : (Fin (n+1)→ℝ)→SKFock.Fock J :=
  gapWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) x n

omit [DecidableEq J] in
theorem originalGapWord_continuous {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (x : SKFock.Fock J) (n : ℕ) :
    Continuous (originalGapWord hΩ Γ g x n) :=
  gapWord_continuous (originalDiagonalOrbit_continuous hΩ g) (originalDiagonalOrbit_loc hΩ g) x n

omit [DecidableEq J] in
theorem originalGapWord_eq {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (x : SKFock.Fock J) (n : ℕ) :
    originalGapWord hΩ Γ g x n (fun i => d i) = originalCalendarWord Ω g hΩ Γ d x n := by
  have hD (i : ℕ) : originalDiagonalOrbit hΩ g (d i) =
      realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) (d i).property.le := by
    simp only [originalDiagonalOrbit,spectralOrbit,max_eq_left (d i).property.le]
  induction n with
  | zero => simp only [originalGapWord,gapWord,originalCalendarWord,Fin.val_zero,hD]
  | succ n hn =>
    have hn' : gapWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) x n (fun i => d i) =
        originalCalendarWord Ω g hΩ Γ d x n := hn
    simp only [originalGapWord,gapWord,originalCalendarWord,Fin.val_last,Fin.val_castSucc,hn',hD,
      smul_apply,originalPauliX_action]

def extendPositiveClock {n : ℕ} (d : Fin (n+1)→ℝ) (hd : ∀j,0<d j)
    (j : ℕ) : {t : ℝ // 0<t} :=
  if hj : j<n+1 then ⟨d ⟨j,hj⟩,hd ⟨j,hj⟩⟩ else ⟨1,zero_lt_one⟩

theorem extendPositiveClock_apply {n : ℕ} (d : Fin (n+1)→ℝ) (hd : ∀j,0<d j)
    (j : Fin (n+1)) : (extendPositiveClock d hd j : ℝ)=d j := by
  simp only [extendPositiveClock,dif_pos j.isLt]

theorem extendPositiveClock_clockSum {n : ℕ} (d : Fin (n+1)→ℝ) (hd : ∀j,0<d j) :
    orderedClockSum (fun i => extendPositiveClock d hd i) n = ∑ i,d i := by
  rw [orderedClockSum,Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl (fun i hi => by simp only [extendPositiveClock,dif_pos (Finset.mem_range.mp hi)])

/-- Absolute basis trace bound for the true bounded ΓX strong operator gap
word, uniform over positive calendars with fixed β. -/
theorem originalGapWord_absolute_bound {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (n : ℕ)
    (d : Fin (n+1)→ℝ) (hd : ∀j,0<d j) :
    (∑' i,ENNReal.ofReal |⟪b i,originalGapWord hΩ Γ g (b i) n d⟫_ℝ|) ≤
      ENNReal.ofReal (originalWordTraceCeiling Ω g (∑ j,d j)*((n:ℝ)+1)^Fintype.card J*|Γ|^n) := by
  have he : (fun i : Fin (n+1) => (extendPositiveClock d hd i : ℝ))=d :=
    funext (extendPositiveClock_apply d hd)
  have hh := actual_original_calendar_absolute_diagonal hΩ Γ g (extendPositiveClock d hd) n b
  simp_rw [←originalGapWord_eq hΩ Γ g _ _ n,he,extendPositiveClock_clockSum] at hh
  exact hh

omit [DecidableEq J] in
theorem originalGapWord_vector_bound {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (x : SKFock.Fock J) (n : ℕ) (d : Fin (n+1)→ℝ)
    (hd : ∀i,0≤d i) :
    ‖originalGapWord hΩ Γ g x n d‖≤
      (Real.exp (physicalElastic Ω g*(∑ i,d i))*‖x‖)*|Γ|^n := by
  have hD (t : ℝ) (ht : 0≤t) :
      ‖originalDiagonalOrbit hΩ g t‖≤Real.exp (physicalElastic Ω g*t) := by
    simpa only [max_eq_left ht,mul_comm t] using originalDiagonalOrbit_norm hΩ g t
  have hX : ‖(Γ • originalPauliX : SKFock.Fock J→L[ℝ] SKFock.Fock J)‖≤|Γ| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) originalPauliX_norm_le
  induction n with
  | zero =>
    have hsum : (∑ i,d i)=d 0 := by simp
    simpa only [originalGapWord,gapWord,hsum,pow_zero,mul_one] using
      ((originalDiagonalOrbit hΩ g (d 0)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hD (d 0) (hd 0)) (norm_nonneg _))
  | succ n hn =>
    let e (i : Fin (n+1)) := d i.castSucc
    let t := d (Fin.last (n+1))
    let B : SKFock.Fock J→L[ℝ] SKFock.Fock J := Γ • originalPauliX
    let y := originalGapWord hΩ Γ g x n e
    have hy := hn e (fun i => hd i.castSucc)
    have ht := hd (Fin.last (n+1))
    change ‖originalDiagonalOrbit hΩ g t (B y)‖≤_
    calc
      _ ≤ Real.exp (physicalElastic Ω g*t)*(|Γ| *((Real.exp (physicalElastic Ω g*(∑ i,e i))*‖x‖)*|Γ|^n)) := by
        refine ((originalDiagonalOrbit hΩ g t).le_opNorm _).trans ?_
        apply mul_le_mul (hD t ht) _ (norm_nonneg _) (Real.exp_pos _).le
        exact (B.le_opNorm y).trans (mul_le_mul hX hy (norm_nonneg _) (abs_nonneg _))
      _ = _ := by
        have hs : (∑ i,d i)=(∑ i,e i)+t := Fin.sum_univ_castSucc d
        rw [hs,mul_add,Real.exp_add,pow_succ]
        ring

set_option maxHeartbeats 1000000 in
omit [DecidableEq J] in
theorem originalGapWord_integral_summable {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (x : SKFock.Fock J) {β : ℝ} (hβ : 0≤β) :
    Summable (fun n => gapCalendarIntegral n β (originalGapWord hΩ Γ g x n)) := by
  apply Summable.of_norm
  let C := Real.exp (physicalElastic Ω g*β)*‖x‖
  let A (n : ℕ) := C*((|Γ| * β)^n/(n.factorial:ℝ))
  have hA : Summable A := (Real.summable_pow_div_factorial (|Γ| * β)).mul_left C
  refine Summable.of_nonneg_of_le (f:=A)
    (g:=fun n : ℕ => ‖gapCalendarIntegral n β (originalGapWord hΩ Γ g x n)‖)
    (fun _ => norm_nonneg _) ?_ hA
  intro n
  change ‖gapCalendarIntegral n β (originalGapWord hΩ Γ g x n)‖≤
    C*((|Γ| * β)^n/(n.factorial:ℝ))
  have h := gapCalendarIntegral_bound n hβ (by positivity : 0≤C*|Γ|^n)
    (originalGapWord_continuous hΩ Γ g x n) (fun d hd hs => by
        simpa only [hs,C] using originalGapWord_vector_bound hΩ Γ g x n d hd)
  refine h.trans_eq ?_
  rw [orderedVolume_factorial,mul_pow]
  ring

#print axioms originalGapWord_absolute_bound
#print axioms originalGapWord_integral_summable
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualFullOrderedTrace


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem abs_summable_of_bound {I : Type*} {f : I→ℝ} {M : ℝ}
    (h : (∑' i,ENNReal.ofReal |f i|)≤ENNReal.ofReal M) : Summable (fun i => |f i|) := by
  have hn : (∑' i,ENNReal.ofReal |f i|) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _)] using hs

/-- Full trace of the exact spin word at the physical ordered gap
calendar, including signs and all normal-ordering scalars. -/
def originalGapTrace {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (n : ℕ) (d : Fin (n+1)→ℝ) : ℝ :=
  ∑' q : SKFock.Index J,
    ⟪originalOccupationBasis q,originalGapWord hΩ Γ g (originalOccupationBasis q) n d⟫_ℝ

omit [DecidableEq J] in
theorem originalWordTraceCeiling_nonneg {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    {β : ℝ} (hβ : 0<β) :
    0≤originalWordTraceCeiling Ω g β := by
  unfold originalWordTraceCeiling physicalBathTraceCeiling
  have h : 0≤∏ j,Real.exp (β*(g j)^2/Ω j)/(Ω j*β) :=
    Finset.prod_nonneg (fun j _ => div_nonneg (Real.exp_pos _).le (mul_nonneg (hΩ j).le hβ.le))
  positivity

/-- The sum over exact eigenvalues of the original nonzero-transverse
Hamiltonian equals the entire physical calendar trace series, with an
absolute double-series certificate. Both the countable occupation trace
and the true ordered time integral are interchanged, by the checked
longest-interval bound and not by a truncation hypothesis. -/
theorem original_full_ordered_trace {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    {β : ℝ} (hβ : 0<β) :
    (∑' i,Real.exp (-β*ell i))=∑' n,gapCalendarIntegral n β (originalGapTrace hΩ Γ g n) := by
  classical
  let a : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
  let f (n : ℕ) (q : SKFock.Index J) (d : Fin (n+1)→ℝ) :=
    ⟪a q,originalGapWord hΩ Γ g (a q) n d⟫_ℝ
  let v (n : ℕ) (q : SKFock.Index J) := gapCalendarIntegral n β (f n q)
  let M := originalWordTraceCeiling Ω g β
  let P (n : ℕ) := M*((n:ℝ)+1)^Fintype.card J*|Γ|^n
  have hM : 0≤M := originalWordTraceCeiling_nonneg hΩ g hβ
  have hP (n : ℕ) : 0≤P n := by unfold P; positivity
  have hfc (n : ℕ) (q : SKFock.Index J) : Continuous (f n q) :=
    (innerSL ℝ (a q)).continuous.comp (originalGapWord_continuous hΩ Γ g (a q) n)
  have hp (n : ℕ) (d : Fin (n+1)→ℝ) (hpos : ∀j,0<d j) (hsum : (∑ j,d j)=β) :
      (∑' q,ENNReal.ofReal |f n q d|)≤ENNReal.ofReal (P n) := by
    simpa only [f,P,M,hsum] using originalGapWord_absolute_bound hΩ Γ g a n d hpos
  have habs (n : ℕ) : (∑' q,ENNReal.ofReal |v n q|)≤
      ENNReal.ofReal (M*((n:ℝ)+1)^Fintype.card J*((|Γ| *β)^n/(n.factorial:ℝ))) := by
    have h := gapCalendarIntegral_absolute_sum n hβ (hP n) (f n) (hfc n) (hp n)
    change (∑' q,ENNReal.ofReal |v n q|)≤_ at h
    refine h.trans_eq ?_
    rw [orderedVolume_factorial,mul_pow]
    unfold P
    congr 1
    ring
  obtain ⟨hs,hexch⟩ := ordered_trace_exchange v (Fintype.card J) hM (mul_nonneg (abs_nonneg _) hβ.le) habs
  have hti (n : ℕ) :
      (∑' q,v n q) = gapCalendarIntegral n β (originalGapTrace hΩ Γ g n) := by
    let F (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ) := ∑ q∈s,f n q d
    have hF (s : Finset (SKFock.Index J)) : Continuous (F s) :=
      continuous_finsetSum _ (fun q _ => hfc n q)
    have hFB (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ)
        (hd : ∀j,0<d j) (hc : (∑ j,d j)=β) :
        ‖F s d‖≤P n := by
      have h := finite_clock_sum_norm_le s (f n) (hP n) (hp n d hd hc)
      exact h
    have hT := gapCalendarIntegral_tendsto n hβ (hP n) F (originalGapTrace hΩ Γ g n) hF hFB
      (fun d hd hc => by
        have hS := abs_summable_of_bound (hp n d hd hc)
        exact (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hS)).hasSum)
    let r (s : Finset (SKFock.Index J)) := ∑ q∈s,v n q
    have hr (s : Finset (SKFock.Index J)) : gapCalendarIntegral n β (F s)=r s :=
      gapCalendarIntegral_finset_sum s n β (f n) (fun q _ => hfc n q)
    simp_rw [hr] at hT
    have hsum : Summable (fun q => v n q) := Summable.of_norm
      (by simpa only [Real.norm_eq_abs] using hs.prod_factor n)
    have ht0 : Tendsto r atTop (𝓝 (∑' q,v n q)) := hsum.hasSum
    exact tendsto_nhds_unique ht0 hT
  have hdiag (q : SKFock.Index J) :
      ⟪a q,realSpectralHeat b ell (originalEigenvalue_floor hΩ Γ g b ell hb) hβ.le (a q)⟫_ℝ =
        ∑' n,v n q := by
    let x : SKFock.bathDomain Ω := ⟨a q,by
      change originalOccupationBasis q ∈ SKFock.bathDomain Ω
      rw [originalOccupationBasis_at]
      exact SKFock.single_mem_bathDomain Ω q 1⟩
    let L : SKFock.Fock J→L[ℝ] ℝ := innerSL ℝ (a q)
    have h := original_fock_spin_series hΩ Γ g b ell hb hβ.le x
    dsimp only at h
    have hh (n : ℕ) : dysonWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) (a q) n β =
        gapCalendarIntegral n β (originalGapWord hΩ Γ g (a q) n) :=
      (gapCalendarIntegral_eq_dyson (originalDiagonalOrbit_continuous hΩ g)
        (originalDiagonalOrbit_loc hΩ g) (a q) n β).symm
    change spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb) β (a q) =
      ∑' n,dysonWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) (a q) n β at h
    simp_rw [hh] at h
    have he := congrArg L h
    rw [L.map_tsum (originalGapWord_integral_summable hΩ Γ g (a q) hβ.le)] at he
    simp_rw [gapCalendarIntegral_mapL _ _ L (originalGapWord_continuous hΩ Γ g (a q) _)] at he
    have hL (n : ℕ) : (L ∘ originalGapWord hΩ Γ g (a q) n)=f n q := by
      funext d
      exact innerSL_apply_apply ℝ _ _
    simp_rw [hL] at he
    simpa only [spectralOrbit,max_eq_left hβ.le,L,innerSL_apply_apply,v] using he
  rw [←spectral_heat_real_partition a b ell (originalEigenvalue_floor hΩ Γ g b ell hb) hβ.le]
  simp_rw [hdiag]
  rw [hexch]
  simp_rw [hti]

#print axioms original_full_ordered_trace
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalNormalizingPath


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
/-- Modification on the degenerate faces of the ordered physical simplex
does not change any iterated Bochner integral of a real calendar. -/
theorem gapCalendarIntegral_congr_positive (n : ℕ) {β : ℝ} (hβ : 0<β)
    {f g : (Fin (n+1)→ℝ)→ℝ}
    (h : ∀ d, (∀ i,0<d i) → (∑ i,d i)=β → f d=g d) :
    gapCalendarIntegral n β f=gapCalendarIntegral n β g := by
  induction n generalizing β with
  | zero =>
    exact h (fun _ => β) (fun _ => hβ) (by simp)
  | succ n hn =>
    rw [gapCalendarIntegral,gapCalendarIntegral,intervalIntegral.integral_of_le hβ.le,
      intervalIntegral.integral_of_le hβ.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    apply hn hs.1
    intro d hd hsum
    apply h
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last] using sub_pos.mpr hs.2
      · simpa only [Fin.snoc_castSucc] using hd k
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last,Fin.snoc_castSucc,hsum]
      ring

omit [DecidableEq J] in
private theorem occupationSinglePlace (s : Bool) (q : J→ℕ) :
    originalSpinPlace s (lp.single 2 q 1) =
      (lp.single (E:=fun _ : SKFock.Index J => ℝ) 2 (s,q) 1 : SKFock.Fock J) := by
  apply lp.ext
  funext r
  rcases r with ⟨r,p⟩
  by_cases hr : r=s
  · subst r
    simp [originalSpinPlace_at,Pi.single_apply]
  · simp [originalSpinPlace_at,hr]

noncomputable def physicalCalendarRate {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) : J→ℝ :=
  Classical.choose (finite_calendar_common_weight hΩ d n)

omit [Fintype J] [DecidableEq J] in
theorem physicalCalendarRate_pos {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) : ∀ j,0<physicalCalendarRate hΩ d n j :=
  (Classical.choose_spec (finite_calendar_common_weight hΩ d n)).1

omit [Fintype J] [DecidableEq J] in
theorem physicalCalendarRate_bound {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) :
    ∀ j i,i≤n→physicalCalendarRate hΩ d n j≤diagRate (Ω j) (d i)/8 :=
  (Classical.choose_spec (finite_calendar_common_weight hΩ d n)).2

/-- Literal real spin-bath path word after closing and integrating the
spatial oscillator endpoint variables, with exact physical gaps. Every
odd number of spin flips gives zero, and all even weights retain the
original Γ^n and normal-ordering e^(βΣΩ/2) scalars. -/
def closedPhysicalGapCoefficient {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) :
    (n : ℕ)→(Fin (n+1)→ℝ)→ℝ
  | 0,d => Real.exp (d 0*zeroPoint Ω)*
      (∫ x, spinDiagonalKernel Ω g (d 0) x x ∂spinPhysicalVolume J)
  | n+1,d => if hd : ∀ j,0<d j then
      let t := extendPositiveClock d hd
      let a := physicalCalendarRate hΩ t (n+1)
      let ha := physicalCalendarRate_pos hΩ t (n+1)
      let hc := physicalCalendarRate_bound hΩ t (n+1)
      if Even (n+1) then
        (Γ^(n+1)*Real.exp ((∑ i∈range (n+1+1), (t i : ℝ))*zeroPoint Ω)) *
          ∑ s : Bool, ∫ x,∫ y,finiteDrivenKernel Ω
            (physicalSpinForce Ω g (spinAfter s (n+1))) (t (n+1)) y x *
              (physicalCalendarKernel hΩ g s t a ha n
                (fun j i hi => hc j i (hi.trans (Nat.le_succ n)))).value x y
      else 0
    else 0

theorem originalGapTrace_closedPhysical {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (n : ℕ) (d : Fin (n+1)→ℝ) (hd : ∀ j,0<d j) :
    originalGapTrace hΩ Γ g n d = closedPhysicalGapCoefficient hΩ Γ g n d := by
  classical
  cases n with
  | zero =>
    have hpos := hd 0
    let t := d 0/2
    have ht : 0<t := by unfold t; positivity
    have htime : t+t=d 0 := by unfold t; ring
    have h := original_diagonal_partition_physical hΩ ht g
    rw [htime] at h
    change (∑' q : SKFock.Index J, ⟪originalOccupationBasis q,
      originalDiagonalOrbit hΩ g (d 0) (originalOccupationBasis q)⟫_ℝ)=_
    simp only [originalDiagonalOrbit,spectralOrbit,max_eq_left hpos.le]
    rw [spectral_heat_real_partition]
    exact h
  | succ n =>
    let a : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
    let F (q : SKFock.Index J) := ⟪a q,originalGapWord hΩ Γ g (a q) (n+1) d⟫_ℝ
    have h := originalGapWord_absolute_bound hΩ Γ g a (n+1) d hd
    have hs : Summable F := by
      have hn : (∑' q, ENNReal.ofReal |F q|) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
      have hg := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
      apply Summable.of_norm
      simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _),Real.norm_eq_abs] using hg
    change (∑' q,F q)=_
    rw [hs.tsum_prod,tsum_fintype]
    let t := extendPositiveClock d hd
    have ht : (fun i : Fin (n+1+1) => (t i : ℝ))=d := funext (extendPositiveClock_apply d hd)
    let m := physicalCalendarRate hΩ t (n+1)
    have hm : ∀ j,0<m j := physicalCalendarRate_pos hΩ t (n+1)
    have hc := physicalCalendarRate_bound hΩ t (n+1)
    obtain ⟨U,hU⟩ := finiteMode_spatial_unitary hΩ
    have hq (s : Bool) (q : J→ℕ) :
        F (s,q)=
          ⟪originalSpinPlace s (lp.single 2 q 1),
            originalCalendarWord Ω g hΩ Γ t (originalSpinPlace s (lp.single 2 q 1)) (n+1)⟫_ℝ := by
      unfold F a
      rw [originalOccupationBasis_at,←occupationSinglePlace,←ht,originalGapWord_eq]
    have hq' (s : Bool) : (∑' q,F (s,q)) =
        if Even (n+1) then
          (Γ^(n+1)*Real.exp ((∑ i∈range (n+1+1), (t i : ℝ))*zeroPoint Ω)) *
            ∫ x,∫ y,finiteDrivenKernel Ω (physicalSpinForce Ω g (spinAfter s (n+1))) (t (n+1)) y x *
             (physicalCalendarKernel hΩ g s t m hm n (fun j i hi => hc j i (hi.trans (Nat.le_succ n)))).value x y
        else 0 := by
      simp_rw [hq]
      exact original_calendar_closed_physical_trace hΩ Γ g s t m hm n hc U hU
    simp_rw [hq']
    rw [closedPhysicalGapCoefficient,dif_pos hd]
    dsimp only
    by_cases hx : Even (n+1)
    · simp only [hx,if_true]
      rw [Finset.mul_sum]
    · simp only [hx,if_false,Finset.sum_const_zero]

/-- Untruncated finite-oscillator full original Hamiltonian partition
equals the series of actual closed Gaussian spin calendars. This
identity is normalized only after retaining the exact common offset. -/
theorem original_actual_physical_partition {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J))
    (ell : I→ℝ) (hb : ∀ i,∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    {β : ℝ} (hβ : 0<β) :
    (∑' i, Real.exp (-β*ell i)) = ∑' n,gapCalendarIntegral n β (closedPhysicalGapCoefficient hΩ Γ g n) := by
  rw [original_full_ordered_trace hΩ Γ g b ell hb hβ]
  exact tsum_congr (fun n => gapCalendarIntegral_congr_positive n hβ
    (fun d hd _ => originalGapTrace_closedPhysical hΩ Γ g n d hd))

/-- An unconditional original finite-mode Hamiltonian normalization.
The required real frame is built by the checked actual coupled Fock
domain theorem; neither it nor Gibbs summability is a premise. -/
theorem original_actual_thermal_path_exists_frame {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    ∃ (I : Type) (_ : Countable I) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ),
      (∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
        SKFock.coupled Ω hΩ Γ g u=ell i • b i) ∧
      Summable (fun i => Real.exp (-β*ell i)) ∧
      (∑' i,Real.exp (-β*ell i)) =
        ∑' n,gapCalendarIntegral n β (closedPhysicalGapCoefficient hΩ Γ g n) := by
  obtain ⟨I,hI,b,ell,hb⟩ := SKFock.original_countable_real_eigenbasis Ω hΩ Γ g
  exact ⟨I,hI,b,ell,hb,SKFock.original_gibbs_summable Ω hΩ Γ g b ell hb β hβ,
    original_actual_physical_partition hΩ Γ g b ell hb hβ⟩

#print axioms original_actual_physical_partition
#print axioms original_actual_thermal_path_exists_frame
end SK.PhysicalRenewal.Mehl
