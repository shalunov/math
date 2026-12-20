module
public import PosteriorGrades


/-! PaidTransform -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
def maxBill (K : ℝ → ℝ) (q : ℕ) := quotaX q * (1+K 0)
def phaseCost (Γ : ℝ) (K : ℝ → ℝ) (q : ℕ) (s : ℝ) (z : Record) :=
  fee Γ K q z • Complex.exp (s * (z.1:ℂ) * Complex.I)

include h in
theorem chargeRate (q : ℕ) (z : Record) :
    0 ≤ fee Γ K q z ∧ fee Γ K q z ≤ maxBill K q := by
  have p := h.a
  have e : free Γ z.2.1 ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  exact ⟨mul_nonneg (quotaPos _).le (rebateNN h _),
    mul_le_mul_of_nonneg_left (add_le_add e (h.p.dec (by simp))) (quotaPos _).le⟩

theorem phaseCont (sk : Spectral K) (q : ℕ) (s : ℝ) :
    Continuous (phaseCost Γ K q s) := by
  have := specContinuous sk
  unfold phaseCost fee free
  fun_prop

include h in
theorem phaseBound (q : ℕ) (s : ℝ) (z : Record) : ‖phaseCost Γ K q s z‖ ≤ maxBill K q := by
  rw [phaseCost,norm_smul,Real.norm_of_nonneg (chargeRate h q z).1,← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one]
  exact (chargeRate h q z).2

theorem paidWave (sk : Spectral K) (d : ℝ) (q : ℕ) (s : ℝ) :
    charFun (paid g h d q) s =
      ∫ z, phaseCost Γ K q s (ticketMap q z) ∂gradeX g h q d := by
  have m : Measurable (fee Γ K q) := by
    have := specContinuous sk
    unfold fee free
    fun_prop
  rw [charFun_apply_real,paid,charge,integral_map measurable_fst.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (chargeRate h q z).1]
  change (∫ z, phaseCost Γ K q s z ∂records g h d q) = _
  rw [records,integral_map (mapCont _).measurable.aemeasurable
    (phaseCont sk _ _).measurable.aestronglyMeasurable]

theorem paidLimit (sk : Spectral K) (q : ℕ) (s : ℝ) :
    Tendsto (fun l => charFun (paid g h (g.step l) q) s) atTop
      (𝓝 (charFun (paid g h 0 q) s)) := by
  let F := fun z => phaseCost Γ K q s (ticketMap q z)
  have m : Continuous F := (phaseCont sk _ _).comp (mapCont _)
  simp_rw [paidWave g h sk]
  exact (gradeOK g h q).weak (fun _ => F) F (fun _ => m.measurable) m.measurable
    ⟨maxBill K q,fun _ _ => phaseBound h _ _ _,fun _ => phaseBound h _ _ _⟩
    (fun v => (m.tendsto _).comp v)

theorem paidTotal (d : ℝ) (q : ℕ) :
    paid g h d q univ ≤ ENNReal.ofReal (maxBill K q) * meshWalk Γ K d q univ := by
  rw [paid,charge,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  apply (lintegral_mono (g:=fun _ => ENNReal.ofReal (maxBill K q))
    (fun z => ENNReal.ofReal_le_ofReal (chargeRate h q z).2)).trans
  rw [lintegral_const,records,Measure.map_apply (mapCont _).measurable MeasurableSet.univ,
    preimage_univ]
  apply mul_le_mul_right
  have u := reachGrade g h q d univ
  rwa [reachX,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at u

end Marked
end
end

/-! LoadCaps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ d : ℝ} {K : ℝ → ℝ}

theorem extentMass (p : Profile K) (l : 0 ≤ d) :
    extent K d univ = ENNReal.ofReal (bu K d) := by
  rw [extent,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,meshMu]
  split
  · exact discrete_mass p ‹_›
  · have : d = 0 := by linarith
    rw [dm_total p.int p.nn,bu,this,zero_mul,add_zero]

theorem billPos (p : Profile K) (l : 0 ≤ d) : 0 ≤ bu K d :=
  add_nonneg (integral_nonneg p.nn) (mul_nonneg l (p.nn _))

theorem billMono (p : Profile K) (l : d ≤ 1) : bu K d ≤ bu K 1 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right l (p.nn _))

theorem billFree (a : 0 < Γ) : bu (free (2*Γ)) d = eu Γ d := by
  rw [bu,eu,(free_integral (2*Γ) (by positivity)).2,show free (2*Γ) 0 = 1 by simp [free],
    mul_one,show 2/(2*Γ) = 1/Γ by field_simp]

def zeroFee (Γ : ℝ) (K : ℝ → ℝ) (d : ℝ) :=
  bu (free Γ) d + bu K d * bu (free Γ) d ^ 4

theorem extentFin (p : Profile K) (d : ℝ) : IsFiniteMeasure (extent K d) := by
  have := meshFin p d
  unfold extent
  infer_instance

variable (h : Sizes Γ K)
include h
theorem zeroFeeNN (l : 0 ≤ d) : 0 ≤ zeroFee Γ K d :=
  add_nonneg (billPos (free_profile h.a) l) (mul_nonneg (billPos h.p l) (by positivity))

theorem zeroFeeMono (l : 0 ≤ d) (u : d ≤ 1) : zeroFee Γ K d ≤ zeroFee Γ K 1 := by
  have v := billMono (free_profile h.a) u
  exact add_le_add v (mul_le_mul (billMono h.p u)
    (pow_le_pow_left₀ (billPos (free_profile h.a) l) v _) (by positivity)
    (billPos h.p zero_le_one))

theorem walkMass (l : 0 ≤ d) (q : ℕ) :
    meshWalk Γ K d q univ =
      ENNReal.ofReal (zeroFee Γ K d * (eu Γ d * bu K d)^q) := by
  have s := free_profile h.a
  have b := free_profile (mul_pos zero_lt_two h.a)
  have := extentFin h.p d
  have := extentFin s d
  have := extentFin b d
  have sp := billPos s l
  have kp := billPos h.p l
  have ep := billPos b l
  rw [billFree h.a] at ep
  have a := zeroFeeNN h l
  unfold meshWalk
  induction q with
  | zero =>
    rw [walk_zero,Measure.add_apply,pow_zero,mul_one,zeroFee,ENNReal.ofReal_add sp (by positivity)]
    simp only [conv_total,extentMass s l,extentMass h.p l,ENNReal.ofReal_mul kp,ENNReal.ofReal_pow sp]
    ring
  | succ q ih =>
    rw [walk_next,conv_total,conv_total,ih,extentMass h.p l,extentMass b l,billFree h.a,pow_succ,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

def totalCap (Γ : ℝ) (K : ℝ → ℝ) := 1024*(1+K 0)*zeroFee Γ K 1

theorem totalCapNN : 0 ≤ totalCap Γ K :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (h.p.nn _))) (zeroFeeNN h zero_le_one)

theorem paidCap (g : Grid) (l : 0 ≤ d) (u : d ≤ 1) {θ : ℝ}
    (v : eu Γ d * bu K d ≤ θ) (q : ℕ) :
    paid g h d q univ ≤ ENNReal.ofReal (totalCap Γ K * (((q:ℝ)+1)^7 * θ^q)) := by
  have a := h.a
  have s : 0 ≤ eu Γ d := by unfold eu; positivity
  have r := mul_nonneg s (billPos h.p l)
  have b : 0 ≤ maxBill K q := mul_nonneg (quotaPos q).le (add_nonneg zero_le_one (h.p.nn _))
  apply (paidTotal g h d q).trans
  rw [walkMass h l,← ENNReal.ofReal_mul b]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (zeroFeeMono h l u)
    (pow_le_pow_left₀ r v q) (pow_nonneg r q) (zeroFeeNN h zero_le_one)) b).trans_eq
  unfold maxBill quotaX totalCap
  ring

end Marked
end
end

/-! StageLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ d θ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
theorem paidFinite (l : 0 ≤ d) (u : d ≤ 1) (v : eu Γ d * bu K d ≤ θ)
    (t : 0 < θ) (z : θ < 1) : IsFiniteMeasure (paidSum g h d) := by
  constructor
  rw [paidSum,Measure.sum_apply _ MeasurableSet.univ]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (paidCap h g l u v))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (totalCapNN h) (by positivity))
    ((geometric t z 7).mul_left _)]
  exact ENNReal.ofReal_lt_top

theorem paidNorm (l : 0 ≤ d) (u : d ≤ 1) (v : eu Γ d * bu K d ≤ θ)
    (t : 0 < θ) (s : ℝ) (q : ℕ) :
    ‖charFun (paid g h d q) s‖ ≤ totalCap Γ K * (((q:ℝ)+1)^7 * θ^q) := by
  apply (norm_charFun_le _).trans
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (paidCap h g l u v q)).trans
    (ENNReal.toReal_ofReal (mul_nonneg (totalCapNN h) (by positivity))).le

theorem paidIntegral (d : ℝ) [IsFiniteMeasure (paidSum g h d)] (s : ℝ) :
    charFun (paidSum g h d) s = ∫ q, charFun (paid g h d q) s ∂Measure.count := by
  have a := char_int (Q:=paidSum g h d) s
  have l : Integrable (fun q => charFun (paid g h d q) s) Measure.count := by
    apply integrable_count_iff.mpr
    have b := (hasSum_integral_measure a).summable
    simp only [charFun_apply_real]
    exact summable_norm_iff.mpr b
  rw [integral_countable l]
  simp only [charFun_apply_real,Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  exact integral_sum_measure a

include h in
theorem commonMargin (k : (∫ x, K x) < Γ) :
    ∃ r, 0 < r ∧ r < 1 ∧ eu Γ 0 * bu K 0 ≤ r ∧
      ∀ᶠ l in atTop, g.step l ≤ 1 ∧ eu Γ (g.step l) * bu K (g.step l) ≤ r := by
  have b : eu Γ 0 * bu K 0 < 1 := by
    rw [eu,bu,add_zero,zero_mul,add_zero,one_div,inv_mul_lt_iff₀ h.a,mul_one]
    exact k
  obtain ⟨r,a,z⟩ := exists_between (max_lt b zero_lt_one)
  obtain ⟨u,v⟩ := max_lt_iff.mp a
  refine ⟨r,v,z,u.le,?_⟩
  have c : Continuous (fun d => eu Γ d * bu K d) := by unfold eu bu; fun_prop
  filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one),
    ((c.tendsto 0).comp g.fine).eventually (gt_mem_nhds u)] with l w y
  exact ⟨w.le,y.le⟩

theorem totalLimit (sk : Spectral K) (k : (∫ x, K x) < Γ) (s : ℝ) :
    Tendsto (fun l => charFun (paidSum g h (g.step l)) s) atTop
      (𝓝 (charFun (paidSum g h 0) s)) := by
  obtain ⟨r,t,z,v,b⟩ := commonMargin g h k
  have := paidFinite g h le_rfl zero_le_one v t z
  have w := tendsto_integral_filter_of_dominated_convergence (μ:=Measure.count)
    (F:=fun l q => charFun (paid g h (g.step l) q) s)
    (f:=fun q => charFun (paid g h 0 q) s)
    (fun q => totalCap Γ K * (((q:ℝ)+1)^7 * r^q))
    (Eventually.of_forall (fun _ => (measurable_of_countable _).aestronglyMeasurable))
    (b.mono fun l e => ae_of_all _ (paidNorm g h (g.pos l).le e.1 e.2 t s))
    (integrable_count_iff.mpr (((geometric t z 7).mul_left (totalCap Γ K)).norm))
    (ae_of_all _ fun q => paidLimit g h sk q s)
  rw [paidIntegral g h 0]
  apply w.congr'
  filter_upwards [b] with l e
  have := paidFinite g h (g.pos l).le e.1 e.2 t z
  exact (paidIntegral g h (g.step l) s).symm

end Marked
end
end

/-! OpenBound -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (a : 0 < Γ) (sk : Spectral K)
  (hi : Integrable K)

theorem chargedGrid (l : ℕ) (fine : eu Γ (g.step l) * bu K (g.step l) < 1)
    [IsFiniteMeasure (paidSum g ⟨a,bath_profile sk hi⟩ (g.step l))] (h : ℝ)
    (i : SiteX (g.edges l)) :
    variation (site g l) (finiteProper g a sk h l) i ≤
      paidSum g ⟨a,bath_profile sk hi⟩ (g.step l) := by
  apply (signedGrid g a sk hi l fine h i).trans
  let D := latticeData g a sk l 0
  let H : FineX D := ⟨sites g l,hi,fine⟩
  exact @paidCover _ _ _ (schemeX D H 0) g ⟨a,bath_profile sk hi⟩
    (inferInstanceAs (IsFiniteMeasure (paidSum g ⟨a,bath_profile sk hi⟩ (g.step l)))) fine i

def exceptional (h : ℝ) (l : ℕ) :=
  ∑ i, variation (site g l) (finiteProper g a sk h l) i

theorem exceptionalFinite (h : ℝ) (l : ℕ) : IsFiniteMeasure (exceptional g a sk h l) := by
  constructor
  rw [exceptional,Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => (atoms_finite _ _).measure_univ_lt_top

theorem markedBound : ∀ {Γ : ℝ} {K : ℝ → ℝ} (a : 0 < Γ) (sk : Spectral K),
    Integrable K → (∫ t, K t) < Γ →
    ∀ (g : Grid) (h : ℝ), MarkedBound g a sk h := by
  intro Γ K a sk hi k g h
  let b : Sizes Γ K := ⟨a,bath_profile sk hi⟩
  obtain ⟨r,t,z,_,m⟩ := commonMargin g b k
  let good := fun n => g.step n ≤ 1 ∧ eu Γ (g.step n) * bu K (g.step n) ≤ r
  classical
  let U := fun n => if good n then paidSum g b (g.step n) else exceptional g a sk h n
  refine ⟨U,records g b 0,?_,?_,ticketLength g b,ticketLoc g b 0,?_⟩
  · intro n
    unfold U
    split
    · next e => exact paidFinite g b (g.pos n).le e.1 e.2 t z
    · exact exceptionalFinite g a sk h n
  · intro n i
    unfold U
    split
    · next e =>
        have v := paidFinite g b (g.pos n).le e.1 e.2 t z
        exact @chargedGrid Γ K g a sk hi n (e.2.trans_lt z) v h i
    · exact single_le_sum (f:=variation (site g n) (finiteProper g a sk h n))
        (fun _ _ => Measure.zero_le _) (mem_univ i)
  · intro s
    apply (totalLimit g b sk k s).congr'
    filter_upwards [m] with n hn
    rw [show U n = _ from if_pos (show good n from hn)]

end Marked
end
end


#check Marked.chargeRate
#print axioms Marked.chargeRate
#check Marked.phaseCont
#print axioms Marked.phaseCont
#check Marked.phaseBound
#print axioms Marked.phaseBound
#check Marked.paidWave
#print axioms Marked.paidWave
#check Marked.paidLimit
#print axioms Marked.paidLimit
#check Marked.paidTotal
#print axioms Marked.paidTotal
#check Marked.extentMass
#print axioms Marked.extentMass
#check Marked.billPos
#print axioms Marked.billPos
#check Marked.billMono
#print axioms Marked.billMono
#check Marked.billFree
#print axioms Marked.billFree
#check Marked.extentFin
#print axioms Marked.extentFin
#check Marked.zeroFeeNN
#print axioms Marked.zeroFeeNN
#check Marked.zeroFeeMono
#print axioms Marked.zeroFeeMono
#check Marked.walkMass
#print axioms Marked.walkMass
#check Marked.totalCapNN
#print axioms Marked.totalCapNN
#check Marked.paidCap
#print axioms Marked.paidCap
#check Marked.paidFinite
#print axioms Marked.paidFinite
#check Marked.paidNorm
#print axioms Marked.paidNorm
#check Marked.paidIntegral
#print axioms Marked.paidIntegral
#check Marked.commonMargin
#print axioms Marked.commonMargin
#check Marked.totalLimit
#print axioms Marked.totalLimit
#check Marked.chargedGrid
#print axioms Marked.chargedGrid
#check Marked.exceptionalFinite
#print axioms Marked.exceptionalFinite
#check Marked.markedBound
#print axioms Marked.markedBound
