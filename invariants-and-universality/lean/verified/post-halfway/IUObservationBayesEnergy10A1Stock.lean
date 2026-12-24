module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal Topology MeasureTheory Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.PredictionChange

variable {W : Type*} {m0 : MeasurableSpace W} {μ : Measure W} [IsFiniteMeasure μ]

theorem square_conditional_centering {m : MeasurableSpace W} (hm : m≤m0)
    {f : W→ℝ} (hf : MemLp f 2 μ) :
    μ[(f-μ[f | m])^2 | m] =ᵐ[μ] μ[f^2 | m]-μ[f | m]^2 := by
  have hf₀ : Integrable (f ^ 2) μ := hf.integrable_sq
  have hf₁ : Integrable (2 * f * μ[f | m]) μ := by
    rw [mul_assoc]
    exact (memLp_one_iff_integrable.1 <| hf.mul (hf.condExp one_le_two)).const_mul _
  have hf₂ : Integrable (μ[f | m] ^ 2) μ := (hf.condExp one_le_two).integrable_sq
  rw [sub_sq]
  filter_upwards [condExp_add (m := m) (hf₀.sub hf₁) hf₂,
    condExp_sub (m := m) hf₀ hf₁,
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hf₁
      ((hf.integrable one_le_two).const_mul _),
    condExp_ofNat (m := m) 2 f] with w h₀ h₁ h₂ h₃
  simp [h₀,h₁,h₂,h₃,
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow _) hf₂]
  simp [mul_assoc,sq]
  ring

theorem square_conditional_Jensen {m : MeasurableSpace W} (hm : m≤m0)
    {f : W→ℝ} (hf : MemLp f 2 μ) :
    μ[f | m]^2 ≤ᵐ[μ] μ[f^2 | m] := by
  have h0 := condExp_nonneg (μ:=μ) (m:=m)
    (f:=(f-μ[f | m])^2) (ae_of_all _ (fun _=>sq_nonneg _))
  filter_upwards [h0,square_conditional_centering hm hf] with w hw he
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.zero_apply] at hw he ⊢
  linarith

theorem conditional_integral_squared_step {m₁ m₂ : MeasurableSpace W}
    (hm : m₁≤m₂) (hm₂ : m₂≤m0) {f : W→ℝ} (hf : MemLp f 2 μ) :
    (∫ w,μ[(μ[f | m₂]-μ[f | m₁])^2 | m₁] w ∂μ)=
      (∫ w, (μ[f | m₂] w)^2 ∂μ)-(∫ w,(μ[f | m₁] w)^2 ∂μ) := by
  let u := μ[f | m₂]
  let v := μ[f | m₁]
  have hu : MemLp u 2 μ := hf.condExp one_le_two
  have hv : MemLp v 2 μ := hf.condExp one_le_two
  have back : μ[u | m₁]=ᵐ[μ] v := condExp_condExp_of_le hm hm₂
  have h₀ := square_conditional_centering (hm.trans hm₂) hu
  have lefteq : (u-v)^2=ᵐ[μ] (u-μ[u | m₁])^2 :=
    (EventuallyEq.rfl.sub back.symm).pow_const 2
  have h := (condExp_congr_ae (m:=m₁) lefteq).trans
    (h₀.trans (EventuallyEq.rfl.sub (back.pow_const 2)))
  change (∫ w,μ[(u-v)^2 | m₁] w ∂μ)=(∫ w,u w^2 ∂μ)-(∫ w,v w^2 ∂μ)
  rw [integral_congr_ae h]
  change (∫ w,μ[u^2 | m₁] w-v w^2 ∂μ)=_
  rw [integral_sub integrable_condExp hv.integrable_sq,integral_condExp (hm.trans hm₂)]
  rfl

def incrementEnergy (μ : Measure W) (L : Filtration ℕ m0) (f : W→ℝ)
    (n : ℕ) : W→ℝ :=
  μ[(μ[f | L (n+1)]-μ[f | L n])^2 | L n]

omit [IsFiniteMeasure μ] in
theorem incrementEnergy_nonneg (L : Filtration ℕ m0) (f : W→ℝ) (n : ℕ) :
    0 ≤ᵐ[μ] incrementEnergy μ L f n :=
  condExp_nonneg (ae_of_all _ (fun _=>sq_nonneg _))

theorem incrementEnergy_finite_ae (L : Filtration ℕ m0) {f : W→ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ w ∂μ,(∑' n,ENNReal.ofReal (incrementEnergy μ L f n w))<∞ := by
  let V (n : ℕ) := ∫ w,(μ[f | L n] w)^2 ∂μ
  let F (n : ℕ) (w : W) := ENNReal.ofReal (incrementEnergy μ L f n w)
  have hV (n : ℕ) : V n≤∫ w,f w^2 ∂μ := by
    have le := square_conditional_Jensen (L.le n) hf
    calc
      V n ≤ ∫ w, μ[f^2 | L n] w ∂μ :=
        integral_mono_ae (hf.condExp (m:=L n) one_le_two).integrable_sq integrable_condExp le
      _ = _ := integral_condExp (L.le n)
  have hV0 (n : ℕ) : 0≤V n := integral_nonneg (fun _=>sq_nonneg _)
  have hE (n : ℕ) : ∫ w,incrementEnergy μ L f n w ∂μ=V (n+1)-V n :=
    conditional_integral_squared_step (L.mono (Nat.le_succ n)) (L.le _) hf
  have hh n : ∑ i∈Finset.range n,∫ w,incrementEnergy μ L f i w ∂μ=V n-V 0 := by
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ,hn,hE]; ring
  have hFm n : Measurable (F n) :=
    (stronglyMeasurable_condExp.mono (L.le n)).measurable.ennreal_ofReal
  have hI n : (∫⁻ w,F n w ∂μ)=ENNReal.ofReal (∫ w,incrementEnergy μ L f n w ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal integrable_condExp (incrementEnergy_nonneg L f n)).symm
  have hBound n : (∑ i∈Finset.range n,∫⁻ w,F i w ∂μ)≤ENNReal.ofReal (∫ w,f w^2 ∂μ) := by
    simp_rw [hI]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg_of_ae (incrementEnergy_nonneg L f i)),hh]
    exact ENNReal.ofReal_le_ofReal (by linarith [hV n,hV0 0])
  have hTotal : (∫⁻ w,∑' n,F n w ∂μ)≠∞ := by
    rw [lintegral_tsum (fun n=>(hFm n).aemeasurable),ENNReal.tsum_eq_iSup_nat]
    exact ((iSup_le hBound).trans_lt ENNReal.ofReal_lt_top).ne
  exact ae_lt_top (Measurable.tsum hFm) hTotal


def eventMark (E : Set W) : W→ℝ := E.indicator (fun _=>1)

theorem eventMark_bounds (E : Set W) (w : W) : eventMark E w∈Icc 0 1 := by
  by_cases h : w∈E <;> simp [eventMark,h]

theorem eventMark_memLp {E : Set W} (hE : MeasurableSet E) :
    MemLp (eventMark E) 2 μ := by
  apply MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_const.indicator hE)) 1
  exact ae_of_all _ (fun w=>by
    change ‖eventMark E w‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (eventMark_bounds E w).1]
    exact (eventMark_bounds E w).2)

theorem condExp_eventMark_bounds {m : MeasurableSpace W} (hm : m≤m0)
    {E : Set W} (hE : @MeasurableSet W m0 E) : ∀ᵐ w ∂μ, μ[eventMark E | m] w∈Icc 0 1 := by
  have h0 := condExp_nonneg (μ:=μ) (m:=m) (f:=eventMark E)
    (ae_of_all _ (fun w=>(eventMark_bounds E w).1))
  have h1 := condExp_mono (m:=m) ((eventMark_memLp (μ:=μ) hE).integrable one_le_two)
    (integrable_const (1:ℝ)) (ae_of_all _ (fun w=>(eventMark_bounds E w).2))
  rw [condExp_const hm] at h1
  exact h0.and h1

omit [IsFiniteMeasure μ] in
theorem integrable_mul_of_memLp_two {f g : W→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (f*g) μ := memLp_one_iff_integrable.1 (hf.mul hg)

theorem graph_conditioning_bayes {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableEq Z] {H : W→A} {G : W→Z}
    (hH : Measurable H) (hG : Measurable G) {g : A→Z} (hg : Measurable g)
    {I : Set W} (hI : MeasurableSet I) :
    let m := (inferInstance : MeasurableSpace A).comap H
    let M := (inferInstance : MeasurableSpace (A×Z)).comap (fun w=>(H w,G w))
    let E := {w | G w=g (H w)}
    ∀ᵐ w ∂μ,w∈E→
      μ[eventMark I * eventMark E | m] w=
        μ[eventMark I | M] w*μ[eventMark E | m] w := by
  dsimp only
  let m := (inferInstance : MeasurableSpace A).comap H
  let M := (inferInstance : MeasurableSpace (A×Z)).comap (fun w=>(H w,G w))
  let E : Set W := {w | G w=g (H w)}
  let j := eventMark E
  let i := eventMark I
  have hm : m≤m0 := hH.comap_le
  have hM : M≤m0 := (hH.prodMk hG).comap_le
  have hmM : m≤M := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := hT
    exact ⟨Prod.fst ⁻¹' S,measurable_fst hS,rfl⟩
  have hEM : MeasurableSet[M] E := by
    exact ⟨{y : A×Z | y.2=g y.1},measurableSet_eq_fun measurable_snd (hg.comp measurable_fst),rfl⟩
  have hE := hM E hEM
  have hJ : MemLp j 2 μ := eventMark_memLp hE
  have hA : MemLp i 2 μ := eventMark_memLp hI
  let q := μ[i | M]
  let r := μ[j | m]
  have hq : StronglyMeasurable[M] q := stronglyMeasurable_condExp
  obtain ⟨D,hD,eD⟩ := hq.exists_eq_measurable_comp
  let F (x : A) : ℝ := min 1 (max 0 (D (x,g x)))
  let Fh := F ∘ H
  have hF : Measurable F := measurable_const.min (measurable_const.max
    (hD.measurable.comp (measurable_id.prodMk hg)))
  have hFm : Measurable[m] Fh := hF.comp (Measurable.of_comap_le le_rfl)
  have hFB (a : A) : F a∈Icc 0 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hFL : MemLp Fh 2 μ := MemLp.of_bound
    ((hF.comp hH).aestronglyMeasurable) 1 (ae_of_all _ (fun w=>by
      change ‖F (H w)‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (hFB (H w)).1]
      exact (hFB (H w)).2))
  have hEq : ∀ᵐ w ∂μ,w∈E→Fh w=q w := by
    filter_upwards [condExp_eventMark_bounds hM hI] with w hw h
    have he : G w=g (H w) := h
    have hd : q w=D (H w,g (H w)) := by rw [eD,Function.comp_apply,he]
    change min 1 (max 0 (D (H w,g (H w))))=q w
    rw [←hd,max_eq_right hw.1,min_eq_right hw.2]
  have hProd : μ[i*j | M]=ᵐ[μ] q*j :=
    condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_const.indicator hEM) (integrable_mul_of_memLp_two hA hJ)
      (hA.integrable one_le_two)
  have hRewrite : q*j=ᵐ[μ] Fh*j := by
    filter_upwards [hEq] with w hw
    by_cases h : w∈E
    · rw [Pi.mul_apply,Pi.mul_apply,hw h]
    · simp [j,eventMark,h]
  have htower := (condExp_condExp_of_le (μ:=μ) (f:=i*j) hmM hM).symm
  have hCE := htower.trans ((condExp_congr_ae (m:=m) (hProd.trans hRewrite)).trans
    (condExp_mul_of_stronglyMeasurable_left hFm.stronglyMeasurable
      (integrable_mul_of_memLp_two hFL hJ) (hJ.integrable one_le_two)))
  filter_upwards [hCE,hEq] with w hw he hx
  change μ[i*j | m] w=q w*r w
  exact hw.trans (congrArg (fun z=>z*r w) (he hx))

theorem conditional_correlation_identity {m M : MeasurableSpace W} (hmM : m≤M) (hM : M≤m0)
    {I E : Set W} (hI : MeasurableSet[M] I) (hE : @MeasurableSet W m0 E) :
    μ[eventMark I * (μ[eventMark E | M]-μ[eventMark E | m]) | m] =ᵐ[μ]
      μ[eventMark I * eventMark E | m]-μ[eventMark I | m]*μ[eventMark E | m] := by
  let i := eventMark I
  let j := eventMark E
  let u := μ[j | M]
  let r := μ[j | m]
  have hI2 : MemLp i 2 μ := eventMark_memLp (hM I hI)
  have hJ2 : MemLp j 2 μ := eventMark_memLp hE
  have hu : MemLp u 2 μ := hJ2.condExp one_le_two
  have hr : MemLp r 2 μ := hJ2.condExp one_le_two
  have hNext : μ[i*j | M]=ᵐ[μ] i*u :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator hI)
      (integrable_mul_of_memLp_two hI2 hJ2) (hJ2.integrable one_le_two)
  have he₁ : μ[i*u | m]=ᵐ[μ] μ[i*j | m] :=
    (condExp_congr_ae (m:=m) hNext.symm).trans (condExp_condExp_of_le hmM hM)
  have he₂ : μ[i*r | m]=ᵐ[μ] μ[i | m]*r :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
      (integrable_mul_of_memLp_two hI2 hr) (hI2.integrable one_le_two)
  change μ[i*(u-r) | m] =ᵐ[μ] μ[i*j | m]-μ[i | m]*r
  rw [mul_sub]
  exact (condExp_sub (integrable_mul_of_memLp_two hI2 hu) (integrable_mul_of_memLp_two hI2 hr) m).trans
    (he₁.sub he₂)


theorem conditional_vector_prediction_bound {A Z V : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableEq Z] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {H : W→A} {G : W→Z} (hH : Measurable H) (hG : Measurable G)
    {g : A→Z} (hg : Measurable g) (X : W→V) {next : MeasurableSpace W}
    (hX : Measurable[next] X) (hNext : next≤m0)
    (hL : (inferInstance : MeasurableSpace A).comap H≤next) :
    let m := (inferInstance : MeasurableSpace A).comap H
    let M := (inferInstance : MeasurableSpace (A×Z)).comap (fun w=>(H w,G w))
    let E := {w | G w=g (H w)}
    let d := μ[eventMark E | next]-μ[eventMark E | m]
    ∀ᵐ w ∂μ,w∈E→1/2≤μ[eventMark E | m] w→
      (∑ v : V,(μ[eventMark (X ⁻¹' {v}) | M] w-μ[eventMark (X ⁻¹' {v}) | m] w)^2)≤
        4*μ[d^2 | m] w := by
  dsimp only
  let m := (inferInstance : MeasurableSpace A).comap H
  let M := (inferInstance : MeasurableSpace (A×Z)).comap (fun w=>(H w,G w))
  let E : Set W := {w | G w=g (H w)}
  let i (v : V) := eventMark (X ⁻¹' {v})
  let r := μ[eventMark E | m]
  let u := μ[eventMark E | next]
  let d := u-r
  have hE : @MeasurableSet W m0 E := measurableSet_eq_fun hG (hg.comp hH)
  have hI (v : V) : MeasurableSet[next] (X ⁻¹' {v}) := hX (measurableSet_singleton v)
  have hm : m≤m0 := hH.comap_le
  have hJ : MemLp (eventMark E) 2 μ := eventMark_memLp hE
  have hd : MemLp d 2 μ := (hJ.condExp one_le_two).sub (hJ.condExp one_le_two)
  have hDu : ∀ᵐ w ∂μ, |d w|≤1 := by
    filter_upwards [condExp_eventMark_bounds hNext hE,condExp_eventMark_bounds hm hE] with w h₁ h₂
    change u w∈Icc 0 1 at h₁
    change r w∈Icc 0 1 at h₂
    change |u w-r w|≤1
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  have hIm (v : V) : @Measurable W ℝ m0 (borel ℝ) (i v) :=
    measurable_const.indicator (hNext _ (hI v))
  have hd2 (v : V) : MemLp (i v*d) 2 μ := by
    apply MemLp.of_bound ((hIm v).aestronglyMeasurable.mul hd.aestronglyMeasurable) 1
    filter_upwards [hDu] with w hw
    have hIi := eventMark_bounds (X ⁻¹' {v}) w
    change |i v w*d w|≤1
    rw [abs_mul,abs_of_nonneg hIi.1]
    exact (mul_le_mul hIi.2 hw (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hI2 (v : V) : Integrable (i v*d^2) μ := by
    apply hd.integrable_sq.bdd_mul (hIm v).aestronglyMeasurable
    exact ae_of_all _ (fun w=>show ‖i v w‖≤1 from by
      rw [Real.norm_eq_abs,abs_of_nonneg (eventMark_bounds (X ⁻¹' {v}) w).1]
      exact (eventMark_bounds (X ⁻¹' {v}) w).2)
  have hIdent : ∀ᵐ w ∂μ,∀ v : V,
      μ[i v*d | m] w=μ[i v*eventMark E | m] w-μ[i v | m] w*r w := by
    rw [ae_all_iff]
    intro v
    exact conditional_correlation_identity hL hNext (hI v) hE
  have hBayes : ∀ᵐ w ∂μ,∀ v : V,w∈E→μ[i v*eventMark E | m] w=μ[i v | M] w*r w := by
    rw [ae_all_iff]
    intro v
    exact graph_conditioning_bayes hH hG hg (hNext _ (hI v))
  have hJensen : ∀ᵐ w ∂μ,∀ v : V,μ[i v*d | m] w^2≤μ[i v*d^2 | m] w := by
    rw [ae_all_iff]
    intro v
    have e : (i v*d)^2=i v*d^2 := by
      ext w
      by_cases h : X w=v <;> simp [i,eventMark,h]
    have H := square_conditional_Jensen hm (hd2 v)
    rw [e] at H
    exact H
  have he : (∑ v : V,i v*d^2)=d^2 := by
    ext w
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
    rw [Finset.sum_eq_single (X w)]
    · simp [i,eventMark]
    · intro v _ hv
      simp [i,eventMark,Ne.symm hv]
    · simp
  have hsum := (condExp_finsetSum (s:=Finset.univ) (fun v _=>hI2 v) m).symm
  rw [he] at hsum
  filter_upwards [hIdent,hBayes,hJensen,hsum] with w hi hb hj hsu hw hr
  change (∑ v : V,(μ[i v | M] w-μ[i v | m] w)^2)≤4*μ[d^2 | m] w
  have hv (v : V) : (μ[i v | M] w-μ[i v | m] w)^2≤4*μ[i v*d^2 | m] w := by
    let x := μ[i v | M] w-μ[i v | m] w
    have e : μ[i v*d | m] w=r w*x := by rw [hi v,hb v hw]; ring
    have hh := hj v
    rw [e,mul_pow] at hh
    have hg₀ : (1/2:ℝ)≤r w := hr
    have hquarter : (1/4:ℝ)≤r w^2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_right hquarter (sq_nonneg x)
    dsimp [x] at hb hh ⊢
    linarith
  calc
    _ ≤ ∑ v : V, 4*μ[i v*d^2 | m] w := Finset.sum_le_sum (fun v _=>hv v)
    _ = _ := by rw [←Finset.mul_sum,←Finset.sum_apply,hsu]

end InvariantsUniversality.InvariantChoice.PredictionChange
end
#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.incrementEnergy_finite_ae

#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.conditional_vector_prediction_bound
