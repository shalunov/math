module
public import PrintedCompactRadonKernel
import all PrintedCompactRadonKernel
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

public import PrintedPositiveCompactCoinTail
import all PrintedPositiveCompactCoinTail
public import Mathlib.Topology.Bases
public import Mathlib.Logic.Equiv.List
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph

public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
section DualModulus
universe uk ux
variable {𝕜 : Type uk} [RCLike 𝕜] {X : Type ux} [TopologicalSpace X] [CompactSpace X]

def realDualTestValues (Λ : C(X,𝕜) →L[𝕜] 𝕜) (f : C(X,ℝ)) : Set ℝ :=
  {r | ∃ g : C(X,𝕜), (∀ x,‖g x‖≤f x) ∧ r=RCLike.re (Λ g)}

def realDualModulus (Λ : C(X,𝕜) →L[𝕜] 𝕜) (f : C(X,ℝ)) : ℝ :=
  sSup (realDualTestValues Λ f)

theorem realDualTestValues_bdd (Λ : C(X,𝕜) →L[𝕜] 𝕜) (f : C(X,ℝ)) :
    BddAbove (realDualTestValues Λ f) := by
  refine ⟨‖Λ‖*‖f‖,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have hg' : ‖g‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun x=>
    (hg x).trans ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f x)))
  exact (RCLike.re_le_norm _).trans ((Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg' (norm_nonneg _)))

theorem realDualTestValues_nonempty (Λ : C(X,𝕜) →L[𝕜] 𝕜) {f : C(X,ℝ)}
    (hf : 0≤f) : (realDualTestValues Λ f).Nonempty :=
  ⟨0,0,(fun x=>by simpa using hf x),by simp⟩

theorem realDualModulus_ge (Λ : C(X,𝕜) →L[𝕜] 𝕜) {f : C(X,ℝ)}
    {g : C(X,𝕜)} (hg : ∀ x,‖g x‖≤f x) :
    RCLike.re (Λ g)≤realDualModulus Λ f :=
  le_csSup (realDualTestValues_bdd Λ f) ⟨g,hg,rfl⟩

theorem realDualModulus_ge_norm (Λ : C(X,𝕜) →L[𝕜] 𝕜) {f : C(X,ℝ)}
    (hf : 0≤f) {g : C(X,𝕜)} (hg : ∀ x,‖g x‖≤f x) :
    ‖Λ g‖≤realDualModulus Λ f := by
  by_cases hz : Λ g=0
  · simpa [hz] using realDualModulus_ge Λ (g:=0) (fun x=>by simpa using hf x)
  let u : 𝕜 := (starRingEnd 𝕜) (Λ g) / (‖Λ g‖ : 𝕜)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_div,RCLike.norm_conj,RCLike.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  have hh : ∀ x, ‖(u • g) x‖≤f x := by
    intro x
    change ‖u * g x‖≤f x
    simpa [norm_mul,hu] using hg x
  have hr := realDualModulus_ge Λ hh
  have he : u * Λ g=(‖Λ g‖ : 𝕜) := by
    dsimp [u]
    rw [div_mul_eq_mul_div, RCLike.conj_mul]
    field_simp [norm_ne_zero_iff.mpr hz]
  rwa [map_smul,smul_eq_mul,he,RCLike.ofReal_re] at hr

theorem realDualModulus_zero (Λ : C(X,𝕜) →L[𝕜] 𝕜) : realDualModulus Λ 0 = 0 := by
  have he : realDualTestValues Λ 0={0} := by
    ext r
    constructor
    · rintro ⟨g,hg,rfl⟩
      have : g=0 := by
        ext x
        exact norm_eq_zero.mp (le_antisymm (hg x) (norm_nonneg _))
      simp [this]
    · intro hr
      rw [mem_singleton_iff.mp hr]
      exact ⟨0,by simp,by simp⟩
  simp [realDualModulus,he]

/-- Exact continuous proportional splitting of one test by two nonnegative
continuous real ceilings, including their simultaneous zeros. -/
theorem split_continuous_dual_test {f h : C(X,ℝ)} (hf : 0≤f) (hh : 0≤h)
    {g : C(X,𝕜)} (hg : ∀ x,‖g x‖≤f x+h x) :
    ∃ u v : C(X,𝕜), (∀ x,‖u x‖≤f x) ∧ (∀ x,‖v x‖≤h x) ∧ g=u+v := by
  let s (x : X) := f x+h x
  let u (x : X) : 𝕜 := (f x/s x) • g x
  have hs (x : X) : 0≤s x := add_nonneg (hf x) (hh x)
  have hu (x : X) : ‖u x‖≤f x := by
    change ‖(f x/s x) • g x‖≤f x
    have hn : ‖f x/s x‖=f x/s x := Real.norm_of_nonneg (div_nonneg (hf x) (hs x))
    rw [norm_smul,hn]
    by_cases H : s x=0
    · simpa [H] using hf x
    · calc
        f x / s x * ‖g x‖ ≤ f x / s x * s x :=
          mul_le_mul_of_nonneg_left (hg x) (div_nonneg (hf x) (hs x))
        _ = f x := div_mul_cancel₀ _ H
  have huc : Continuous u := by
    refine continuous_iff_continuousAt.mpr (fun x=>?_ )
    by_cases H : s x=0
    · have hf0 : f x=0 := by
        dsimp [s] at H
        exact le_antisymm ((le_add_of_nonneg_right (hh x)).trans H.le) (hf x)
      have hu0 : u x=0 := norm_eq_zero.mp (le_antisymm ((hu x).trans hf0.le) (norm_nonneg _))
      rw [ContinuousAt,hu0]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun y=>f y) (𝓝 x) (𝓝 0) from hf0 ▸ f.continuous.continuousAt) (fun y=>norm_nonneg _) hu
    · exact ((f.continuous.continuousAt.div (f.continuous.continuousAt.add
        h.continuous.continuousAt) H).smul g.continuous.continuousAt)
  let U : C(X,𝕜) := ⟨u,huc⟩
  let V : C(X,𝕜) := g-U
  refine ⟨U,V,hu,?_,by simp [V]⟩
  intro x
  change ‖g x-u x‖≤h x
  by_cases H : s x=0
  · have hg0 : g x=0 := norm_eq_zero.mp (le_antisymm ((hg x).trans H.le) (norm_nonneg _))
    simpa [u,hg0] using hh x
  · have he : 1-f x/s x=h x/s x := by field_simp; simp [s]
    have hd : g x-u x=(h x/s x) • g x := by
      rw [←he,sub_smul,one_smul]
    have hn : ‖h x/s x‖=h x/s x := Real.norm_of_nonneg (div_nonneg (hh x) (hs x))
    rw [hd,norm_smul,hn]
    calc
      h x/s x * ‖g x‖ ≤ h x/s x * s x :=
        mul_le_mul_of_nonneg_left (hg x) (div_nonneg (hh x) (hs x))
      _ = _ := div_mul_cancel₀ _ H

#print axioms realDualModulus_ge_norm
#print axioms split_continuous_dual_test
end DualModulus
section RealDualModulusLinear
universe uk ux
variable {𝕜 : Type uk} [RCLike 𝕜] {X : Type ux} [TopologicalSpace X] [CompactSpace X]
variable (Λ : C(X,𝕜) →L[𝕜] 𝕜)

theorem realDualModulus_nonneg {f : C(X,ℝ)} (hf : 0≤f) :
    0≤realDualModulus Λ f := by
  simpa using realDualModulus_ge Λ (g:=0) (fun x=>by simpa using hf x)

theorem realDualModulus_add {f h : C(X,ℝ)} (hf : 0≤f) (hh : 0≤h) :
    realDualModulus Λ (f+h)=realDualModulus Λ f+realDualModulus Λ h := by
  apply le_antisymm
  · apply csSup_le (realDualTestValues_nonempty Λ (show 0≤f+h from fun x=>add_nonneg (hf x) (hh x)))
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := split_continuous_dual_test hf hh hg
    simpa only [map_add] using add_le_add (realDualModulus_ge Λ hu) (realDualModulus_ge Λ hv)
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨_,⟨u,hu,rfl⟩,h₁⟩ := exists_lt_of_lt_csSup
      (realDualTestValues_nonempty Λ hf) (show realDualModulus Λ f-ε/2<realDualModulus Λ f by linarith)
    obtain ⟨_,⟨v,hv,rfl⟩,h₂⟩ := exists_lt_of_lt_csSup
      (realDualTestValues_nonempty Λ hh) (show realDualModulus Λ h-ε/2<realDualModulus Λ h by linarith)
    have hsum : ∀ x,‖(u+v) x‖≤(f+h) x := fun x=>
      (norm_add_le (u x) (v x)).trans (add_le_add (hu x) (hv x))
    have ht := realDualModulus_ge Λ hsum
    simp only [map_add] at ht
    linarith

theorem realDualModulus_smul_nonneg {f : C(X,ℝ)} (hf : 0≤f) {r : ℝ} (hr : 0≤r) :
    realDualModulus Λ (r • f)=r*realDualModulus Λ f := by
  rcases hr.eq_or_lt with rfl|hr
  · simp [realDualModulus_zero]
  have hf' : 0≤r • f := fun x=>mul_nonneg hr.le (hf x)
  have sc (u : C(X,𝕜)) :
      RCLike.re (Λ ((r:𝕜) • u))=r*RCLike.re (Λ u) := by
    rw [map_smul,smul_eq_mul,RCLike.re_ofReal_mul]
  have isc (u : C(X,𝕜)) :
      RCLike.re (Λ (((r⁻¹ : ℝ):𝕜) • u))=r⁻¹*RCLike.re (Λ u) := by
    rw [map_smul,smul_eq_mul,RCLike.re_ofReal_mul]
  apply le_antisymm
  · apply csSup_le (realDualTestValues_nonempty Λ hf')
    rintro _ ⟨u,hu,rfl⟩
    have hU (x : X) : ‖((((r⁻¹ : ℝ):𝕜) • u) x)‖≤f x := by
      change ‖(((r⁻¹ : ℝ):𝕜) * u x)‖≤f x
      rw [norm_mul,RCLike.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        r⁻¹*‖u x‖≤r⁻¹*(r*f x) := mul_le_mul_of_nonneg_left (hu x) (inv_nonneg.mpr hr.le)
        _=f x := by rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    have HB := realDualModulus_ge Λ hU
    rw [isc] at HB
    have HB' := mul_le_mul_of_nonneg_left HB hr.le
    rwa [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at HB'
  · have hb : realDualModulus Λ f≤r⁻¹*realDualModulus Λ (r • f) := by
      apply csSup_le (realDualTestValues_nonempty Λ hf)
      rintro _ ⟨u,hu,rfl⟩
      have hU (x : X) : ‖(((r:𝕜) • u) x)‖≤(r • f) x := by
        change ‖(r:𝕜)*u x‖≤r*f x
        simpa only [norm_mul,RCLike.norm_of_nonneg hr.le] using mul_le_mul_of_nonneg_left (hu x) hr.le
      have HB := realDualModulus_ge Λ hU
      rw [sc] at HB
      have HB' := mul_le_mul_of_nonneg_left HB (inv_nonneg.mpr hr.le)
      rwa [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at HB'
    have H := mul_le_mul_of_nonneg_left hb hr.le
    rwa [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at H

end RealDualModulusLinear
section RealDualModulusRadon
universe uk ux
variable {𝕜 : Type uk} [RCLike 𝕜] {X : Type ux} [TopologicalSpace X] [CompactSpace X]
variable (Λ : C(X,𝕜) →L[𝕜] 𝕜)

def realContinuousPosPart (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x=>max (f x) 0,f.continuous.max continuous_const⟩

theorem realContinuousPosPart_nonneg (f : C(X,ℝ)) :
    0≤realContinuousPosPart f := fun _=>le_max_right _ _

theorem realContinuousPosPart_sub_neg (f : C(X,ℝ)) :
    realContinuousPosPart f-realContinuousPosPart (-f)=f := by
  ext x
  change max (f x) 0-max (-f x) 0=f x
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

def realDualModulusLinearFun (f : C(X,ℝ)) : ℝ :=
  realDualModulus Λ (realContinuousPosPart f)-realDualModulus Λ (realContinuousPosPart (-f))

theorem realDualModulusLinearFun_sub {a b : C(X,ℝ)} (ha : 0≤a) (hb : 0≤b) :
    realDualModulusLinearFun Λ (a-b)=realDualModulus Λ a-realDualModulus Λ b := by
  let p := realContinuousPosPart (a-b)
  let n := realContinuousPosPart (-(a-b))
  have he : p+b=n+a := by
    have h : p-n=a-b := realContinuousPosPart_sub_neg _
    calc
      p+b=(p-n)+(n+b) := by abel
      _=(a-b)+(n+b) := by rw [h]
      _=n+a := by abel
  have H := congrArg (realDualModulus Λ) he
  rw [realDualModulus_add Λ (realContinuousPosPart_nonneg _) hb,
    realDualModulus_add Λ (realContinuousPosPart_nonneg _) ha] at H
  change realDualModulus Λ p-realDualModulus Λ n=_
  linarith

theorem realDualModulusLinearFun_nonnegative (f : C(X,ℝ)) (hf : 0≤f) :
    realDualModulusLinearFun Λ f=realDualModulus Λ f := by
  simpa only [sub_zero,realDualModulus_zero] using
    realDualModulusLinearFun_sub Λ hf (show (0 : C(X,ℝ))≤0 from le_rfl)

theorem realDualModulusLinearFun_add (f g : C(X,ℝ)) :
    realDualModulusLinearFun Λ (f+g)=realDualModulusLinearFun Λ f+realDualModulusLinearFun Λ g := by
  let a := realContinuousPosPart f
  let b := realContinuousPosPart (-f)
  let c := realContinuousPosPart g
  let d := realContinuousPosPart (-g)
  have hf : a-b=f := realContinuousPosPart_sub_neg _
  have hg : c-d=g := realContinuousPosPart_sub_neg _
  have he : f+g=(a+c)-(b+d) := by rw [←hf,←hg]; abel
  have ha : 0≤a := realContinuousPosPart_nonneg _
  have hb : 0≤b := realContinuousPosPart_nonneg _
  have hc : 0≤c := realContinuousPosPart_nonneg _
  have hd : 0≤d := realContinuousPosPart_nonneg _
  nth_rw 1 [he]
  rw [realDualModulusLinearFun_sub Λ (show 0≤a+c from fun x=>add_nonneg (ha x) (hc x))
    (show 0≤b+d from fun x=>add_nonneg (hb x) (hd x)),←hf,←hg,
    realDualModulusLinearFun_sub Λ ha hb,realDualModulusLinearFun_sub Λ hc hd,
    realDualModulus_add Λ ha hc,realDualModulus_add Λ hb hd]
  abel

theorem realDualModulusLinearFun_smul (r : ℝ) (f : C(X,ℝ)) :
    realDualModulusLinearFun Λ (r • f)=r • realDualModulusLinearFun Λ f := by
  let a := realContinuousPosPart f
  let b := realContinuousPosPart (-f)
  have hf : a-b=f := realContinuousPosPart_sub_neg _
  have ha : 0≤a := realContinuousPosPart_nonneg _
  have hb : 0≤b := realContinuousPosPart_nonneg _
  by_cases hr : 0≤r
  · rw [←hf,smul_sub,realDualModulusLinearFun_sub Λ (show 0≤r • a from fun x=>mul_nonneg hr (ha x))
      (show 0≤r • b from fun x=>mul_nonneg hr (hb x)),
      realDualModulusLinearFun_sub Λ ha hb,realDualModulus_smul_nonneg Λ ha hr,
      realDualModulus_smul_nonneg Λ hb hr,smul_eq_mul,mul_sub]
  · have hr' : 0≤-r := neg_nonneg.mpr (le_of_not_ge hr)
    have he : r • f=(-r) • b-(-r) • a := by rw [←hf,smul_sub,neg_smul,neg_smul]; abel
    rw [he,realDualModulusLinearFun_sub Λ (show 0≤(-r) • b from fun x=>mul_nonneg hr' (hb x))
      (show 0≤(-r) • a from fun x=>mul_nonneg hr' (ha x)),←hf,
      realDualModulusLinearFun_sub Λ ha hb,realDualModulus_smul_nonneg Λ ha hr',
      realDualModulus_smul_nonneg Λ hb hr',smul_eq_mul]
    ring

def compactDualModulusPositiveLinear : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f=>realDualModulusLinearFun Λ f.toContinuousMap
      map_add' := fun f g=>realDualModulusLinearFun_add Λ f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f=>realDualModulusLinearFun_smul Λ r f.toContinuousMap }
    (fun f hf=>by
      change 0≤realDualModulusLinearFun Λ f.toContinuousMap
      have hf' : 0≤f.toContinuousMap := hf
      rw [realDualModulusLinearFun_nonnegative Λ f.toContinuousMap hf']
      exact realDualModulus_nonneg Λ hf')

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The actual finite positive Radon modulus of a real or complex dual
functional, built without a signed or complex Riesz representation axiom. -/
def realOrComplexDualModulusMeasure : Measure X :=
  RealRMK.rieszMeasure (compactDualModulusPositiveLinear Λ)

instance : (realOrComplexDualModulusMeasure Λ).Regular := by
  unfold realOrComplexDualModulusMeasure
  infer_instance

instance : IsFiniteMeasure (realOrComplexDualModulusMeasure Λ) :=
  ⟨isCompact_univ.measure_lt_top⟩

theorem realOrComplexDualModulusMeasure_integral {f : C(X,ℝ)} (hf : 0≤f) :
    ∫ x,f x ∂(realOrComplexDualModulusMeasure Λ)=realDualModulus Λ f := by
  rw [←realDualModulusLinearFun_nonnegative Λ f hf]
  exact RealRMK.integral_rieszMeasure _ ⟨f,HasCompactSupport.of_compactSpace _⟩

theorem realOrComplexDualModulusMeasure_controls (g : C(X,𝕜)) :
    ‖Λ g‖≤∫ x,‖g x‖ ∂(realOrComplexDualModulusMeasure Λ) := by
  let f : C(X,ℝ) := ⟨fun x=>‖g x‖,g.continuous.norm⟩
  change ‖Λ g‖≤∫ x,f x ∂(realOrComplexDualModulusMeasure Λ)
  rw [realOrComplexDualModulusMeasure_integral Λ (show 0≤f from fun _=>norm_nonneg _)]
  exact realDualModulus_ge_norm Λ (fun _=>norm_nonneg _) (fun _=>le_rfl)

#print axioms realOrComplexDualModulusMeasure_integral
#print axioms realOrComplexDualModulusMeasure_controls
end RealDualModulusRadon
section DiagonalExtension
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

def compactBanachDiagonalAction (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) :
    C(X×X,𝕜) →ₗ[𝕜] C(X×Y,𝕜) where
  toFun F := (⟨fun x=>T (F.curry x),T.continuous.comp F.curry.continuous⟩ : C(X,C(Y,𝕜))).uncurry
  map_add' F G := by
    ext xy
    change T (F.curry xy.1+G.curry xy.1) xy.2=T (F.curry xy.1) xy.2+T (G.curry xy.1) xy.2
    rw [map_add]
    rfl
  map_smul' r F := by
    ext xy
    change T (r • F.curry xy.1) xy.2=(r • T (F.curry xy.1)) xy.2
    rw [map_smul]

theorem compactBanachDiagonalAction_apply (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))
    (F : C(X×X,𝕜)) (x : X) (y : Y) :
    compactBanachDiagonalAction T F (x,y)=T (F.curry x) y := by
  unfold compactBanachDiagonalAction
  rfl

theorem compactBanachDiagonalAction_injective (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))
    (hT : Injective T) : Injective (compactBanachDiagonalAction T) := by
  intro F G h
  ext z
  have he : T (F.curry z.1)=T (G.curry z.1) := by
    ext y
    exact congrArg (fun H : C(X×Y,𝕜)=>H (z.1,y)) h
  exact congrArg (fun f : C(X,𝕜)=>f z.2) (hT he)

variable [MeasurableSpace X] [BorelSpace X]

def diagonalLawFunctional (μ : Measure X) [IsFiniteMeasure μ] :
    C(X×X,𝕜) →ₗ[𝕜] 𝕜 where
  toFun F := ∫ x,F (x,x) ∂μ
  map_add' F G := by
    change ∫ x,F (x,x)+G (x,x) ∂μ = _
    have hF : Integrable (fun x : X=>F (x,x)) μ :=
      (F.continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hG : Integrable (fun x : X=>G (x,x)) μ :=
      (G.continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_add hF hG
  map_smul' r F := by
    change ∫ x,r • F (x,x) ∂μ = _
    rw [integral_smul]
    rfl

def rowIntegralSeminorm (μ : Measure X) [IsFiniteMeasure μ] (b : ℝ≥0) :
    Seminorm 𝕜 C(X×Y,𝕜) where
  toFun G := (b:ℝ)*∫ x,‖G.curry x‖ ∂μ
  map_zero' := by simp [show (fun x : X=>‖(0 : C(X×Y,𝕜)).curry x‖) = 0 from funext (fun _=>norm_zero)]
  neg' G := by
    congr 1
    apply integral_congr_ae
    exact ae_of_all μ (fun x=>norm_neg (G.curry x))
  add_le' G H := by
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ b.coe_nonneg
    rw [←integral_add (G.curry.continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (H.curry.continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    apply integral_mono ((G+H).curry.continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((G.curry.continuous.norm.add H.curry.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    intro x
    exact norm_add_le (G.curry x) (H.curry x)
  smul' r G := by
    have he (x : X) : ‖(r • G).curry x‖=‖r‖*‖G.curry x‖ := by
      rw [ContinuousMap.curry_smul_apply,norm_smul]
    simp_rw [he]
    rw [integral_const_mul]
    ring

theorem rowIntegralSeminorm_continuous (μ : Measure X) [IsFiniteMeasure μ] (b : ℝ≥0) :
    Continuous (rowIntegralSeminorm (𝕜:=𝕜) (Y:=Y) μ b) := by
  apply Seminorm.continuous_of_le (q:=((b * (μ univ).toNNReal) • normSeminorm 𝕜 C(X×Y,𝕜)))
  · exact continuous_const.mul continuous_norm
  · intro G
    change (b:ℝ)*(∫ x,‖G.curry x‖ ∂μ)≤((b:ℝ)*(μ univ).toReal) * ‖G‖
    rw [mul_assoc,←show (∫ _ : X,‖G‖ ∂μ)=(μ univ).toReal*‖G‖ by
      simp [integral_const,measureReal_def]]
    apply mul_le_mul_of_nonneg_left _ b.coe_nonneg
    apply integral_mono (G.curry.continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)
    intro x
    exact (ContinuousMap.norm_le _ (norm_nonneg G)).mpr (fun y=>G.norm_coe_le_norm (x,y))

/-- The actual Hahn–Banach diagonal functional at exactly the integrated
row seminorm used by signed-atom transport, for real or complex scalars. -/
theorem compact_banach_diagonal_hahn_banach
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (μ : Measure X) [IsFiniteMeasure μ] (b : ℝ≥0)
    (hT : Injective T) (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    ∃ Λ : C(X×Y,𝕜) →L[𝕜] 𝕜,
      (∀ F : C(X×X,𝕜),Λ (compactBanachDiagonalAction T F)=∫ x,F (x,x) ∂μ) ∧
      ∀ G : C(X×Y,𝕜),‖Λ G‖≤(b:ℝ)*∫ x,‖G.curry x‖ ∂μ := by
  let A := compactBanachDiagonalAction T
  let E := LinearEquiv.ofInjective A (compactBanachDiagonalAction_injective T hT)
  let D := diagonalLawFunctional (𝕜:=𝕜) μ
  let ℓ : Module.Dual 𝕜 (LinearMap.range A) := D.comp E.symm.toLinearMap
  obtain ⟨Λ,hΛ,hbound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    A.range ℓ (rowIntegralSeminorm_continuous (𝕜:=𝕜) (Y:=Y) μ b)
    (by
      intro x
      let F := E.symm x
      have he : A F=x.val := congrArg Subtype.val (E.apply_symm_apply x)
      change ‖(∫ y,F (y,y) ∂μ)‖≤(b:ℝ)*∫ y,‖(x.val).curry y‖ ∂μ
      rw [←he,←integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono (((F.continuous.comp (continuous_id.prodMk continuous_id)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul (A F).curry.continuous.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      intro y
      exact ((F.curry y).norm_coe_le_norm y).trans (hb (F.curry y)))
  refine ⟨Λ,?_,hbound⟩
  intro F
  have hf := hΛ (E F)
  change Λ (A F)=D (E.symm (E F)) at hf
  rwa [E.symm_apply_apply] at hf

#print axioms compact_banach_diagonal_hahn_banach
end DiagonalExtension
section NonmetricRealLusin
universe uw
variable {W : Type uw} [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable [MeasurableSpace W] [BorelSpace W] (m : Measure W) [m.Regular] [IsFiniteMeasure m]

/-- Radon Lusin compact for a real Borel score on an arbitrary compact
Hausdorff space, not a metrizable-input Lusin theorem. -/
theorem compact_radon_real_lusin {f : W→ℝ} (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : ε≠0) :
    ∃ C : Set W,IsCompact C ∧ m Cᶜ<ε ∧ Continuous (fun w : C=>f w.val) := by
  classical
  let R (j : ℚ×ℚ) : Set W := f ⁻¹' Ioo (j.1:ℝ) (j.2:ℝ)
  let A (j : (ℚ×ℚ)×Bool) : Set W := if j.2 then R j.1 else (R j.1)ᶜ
  have hA (j : (ℚ×ℚ)×Bool) : MeasurableSet (A j) := by
    by_cases h : j.2
    · simpa [A,h,R] using hf measurableSet_Ioo
    · simpa [A,h,R] using (hf measurableSet_Ioo).compl
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ((ℚ×ℚ)×Bool)
  choose K hK hCompact hsmall using fun j=>(hA j).exists_isCompact_sdiff_lt
    (measure_ne_top m _) (hδ j).ne'
  let C := ⋂ j : ℚ×ℚ,K (j,true) ∪ K (j,false)
  have hC : IsClosed C := isClosed_iInter (fun j=>(hCompact (j,true)).isClosed.union
    (hCompact (j,false)).isClosed)
  have hBad : Cᶜ ⊆ ⋃ j,A j \ K j := by
    intro w hw
    change w∉(⋂ j : ℚ×ℚ,K (j,true) ∪ K (j,false)) at hw
    simp only [mem_iInter,not_forall,mem_union,not_or] at hw
    obtain ⟨j,h₁,h₂⟩ := hw
    by_cases h : w∈R j
    · exact mem_iUnion.mpr ⟨(j,true),by simpa [A,h₁] using h⟩
    · exact mem_iUnion.mpr ⟨(j,false),by simpa [A,h₂] using h⟩
  refine ⟨C,hC.isCompact,(measure_mono hBad).trans_lt ((measure_iUnion_le _).trans_lt
    ((ENNReal.tsum_le_tsum (fun j=>(hsmall j).le)).trans_lt hsum)),?_⟩
  apply Real.isTopologicalBasis_Ioo_rat.continuous_iff.mpr
  intro U hU
  simp only [mem_iUnion,mem_singleton_iff] at hU
  obtain ⟨a,b,_,rfl⟩ := hU
  let j : ℚ×ℚ := (a,b)
  have he : (fun w : C=>f w.val) ⁻¹' Ioo (a:ℝ) (b:ℝ) =
      ((Subtype.val : C→W) ⁻¹' K (j,false))ᶜ := by
    ext w
    change w.val∈R j ↔ w.val∉K (j,false)
    have ht : K (j,true)⊆R j := hK (j,true)
    have hf' : K (j,false)⊆(R j)ᶜ := hK (j,false)
    have hw := mem_iInter.mp w.prop j
    constructor
    · exact fun hv hn=>hf' hn hv
    · exact fun hv=>ht (hw.resolve_right hv)
  rw [he]
  exact ((hCompact (j,false)).isClosed.preimage continuous_subtype_val).isOpen_compl

#print axioms compact_radon_real_lusin
end NonmetricRealLusin
section VariationChart
universe uk ux uy uw
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

def compactBanachEvaluationDual (y : Y) : C(X,𝕜) →L[𝕜] 𝕜 :=
  (ContinuousMap.evalCLM 𝕜 y).comp T

def compactBanachVariationKernel (y : Y) : Measure X :=
  realOrComplexDualModulusMeasure (compactBanachEvaluationDual T y)

instance (y : Y) : (compactBanachVariationKernel T y).Regular := by
  unfold compactBanachVariationKernel
  infer_instance

instance (y : Y) : IsFiniteMeasure (compactBanachVariationKernel T y) := by
  unfold compactBanachVariationKernel
  infer_instance

theorem compactBanachEvaluationDual_apply (y : Y) (f : C(X,𝕜)) :
    compactBanachEvaluationDual T y f=T f y := by
  unfold compactBanachEvaluationDual
  rfl

theorem compactBanachVariationKernel_mass (y : Y) :
    compactBanachVariationKernel T y univ≤(‖T‖₊ : ℝ≥0∞) := by
  have h : (compactBanachVariationKernel T y).real univ≤‖T‖ := by
    have he : (∫ _ : X,(1:ℝ) ∂compactBanachVariationKernel T y)=
          (compactBanachVariationKernel T y).real univ := by simp [integral_const]
    rw [←he]
    change (∫ x,(1 : C(X,ℝ)) x ∂(realOrComplexDualModulusMeasure (compactBanachEvaluationDual T y)))≤_
    rw [realOrComplexDualModulusMeasure_integral _ (show 0≤(1 : C(X,ℝ)) from fun _=>zero_le_one)]
    apply csSup_le (realDualTestValues_nonempty _ (show 0≤(1 : C(X,ℝ)) from fun _=>zero_le_one))
    rintro _ ⟨g,hg,rfl⟩
    have hg' : ‖g‖≤1 := (ContinuousMap.norm_le _ zero_le_one).mpr hg
    rw [compactBanachEvaluationDual_apply]
    exact (RCLike.re_le_norm _).trans ((T g).norm_coe_le_norm y |>.trans
      ((T.le_opNorm g).trans (by simpa using mul_le_mul_of_nonneg_left hg' (norm_nonneg T))))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
  exact h

theorem compactBanachVariationKernel_lowerSemi {f : C(X,ℝ)} (hf : 0≤f) :
    LowerSemicontinuous (fun y=>∫ x,f x ∂compactBanachVariationKernel T y) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  let S := {g : C(X,𝕜) // ∀ x, ‖g x‖≤f x}
  have he : (fun y=>∫ x,f x ∂compactBanachVariationKernel T y) ⁻¹' Ioi a =
      ⋃ g : S,(fun y=>RCLike.re (T g.val y)) ⁻¹' Ioi a := by
    ext y
    change a<(∫ x,f x ∂realOrComplexDualModulusMeasure (compactBanachEvaluationDual T y)) ↔ _
    rw [realOrComplexDualModulusMeasure_integral _ hf]
    constructor
    · intro hy
      obtain ⟨_,⟨g,hg,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (realDualTestValues_nonempty _ hf) hy
      exact mem_iUnion.mpr ⟨⟨g,hg⟩,by simpa [compactBanachEvaluationDual_apply] using ht⟩
    · intro hy
      obtain ⟨g,hg⟩ := mem_iUnion.mp hy
      exact (show a<RCLike.re (T g.val y) from hg).trans_le (by
        rw [←compactBanachEvaluationDual_apply]
        exact realDualModulus_ge _ g.prop)
  rw [he]
  exact isOpen_iUnion (fun g=>isOpen_Ioi.preimage (RCLike.continuous_re.comp (T g.val).continuous))

theorem compactBanachVariationKernel_chart {W : Type uw} [TopologicalSpace W]
    (q : C(W,Y)) (hNorm : Continuous (fun w=>(compactBanachVariationKernel T (q w)).real univ)) :
    RadonKernelChartContinuous (fun w=>compactBanachVariationKernel T (q w)) := by
  have H (f : C(X,ℝ)) (hf : 0≤f) :
      Continuous (fun w=>∫ x,f x ∂compactBanachVariationKernel T (q w)) := by
    let g : C(X,ℝ) := ContinuousMap.const X ‖f‖ - f
    have hg : 0≤g := fun x=>(sub_nonneg.mpr
      ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f x)))
    have hlo := (compactBanachVariationKernel_lowerSemi T hf).comp q.continuous
    have hhi := (compactBanachVariationKernel_lowerSemi T hg).comp q.continuous
    apply continuous_iff_lower_upperSemicontinuous.mpr
    refine ⟨hlo,?_⟩
    have he (w : W) : (∫ x,f x ∂compactBanachVariationKernel T (q w))=
        ‖f‖*(compactBanachVariationKernel T (q w)).real univ -
          (∫ x,g x ∂compactBanachVariationKernel T (q w)) := by
      change _= _ - (∫ x,‖f‖-f x ∂compactBanachVariationKernel T (q w))
      rw [integral_sub (integrable_const _) (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),integral_const,smul_eq_mul]
      ring
    simp_rw [he,sub_eq_add_neg]
    exact (continuous_const.mul hNorm).upperSemicontinuous.add hhi.neg
  unfold RadonKernelChartContinuous
  intro f
  have h := (H (realContinuousPosPart f) (realContinuousPosPart_nonneg _)).sub
    (H (realContinuousPosPart (-f)) (realContinuousPosPart_nonneg _))
  convert h using 1
  ext w
  change (∫ x,f x ∂compactBanachVariationKernel T (q w)) = 
    (∫ x,realContinuousPosPart f x ∂compactBanachVariationKernel T (q w))-
      (∫ x,realContinuousPosPart (-f) x ∂compactBanachVariationKernel T (q w))
  rw [←integral_sub ((realContinuousPosPart f).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((realContinuousPosPart (-f)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  exact congrArg (fun g : C(X,ℝ)=>∫ x,g x ∂compactBanachVariationKernel T (q w))
    (realContinuousPosPart_sub_neg f).symm

#print axioms compactBanachVariationKernel_chart
end VariationChart
section PositiveMovingAtom
universe uw ux uy
variable {W : Type uw} [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy}
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace X] [BorelSpace X]
variable (K : W→Measure X) [∀ w,IsFiniteMeasure (K w)] [∀ w,(K w).Regular]
variable (p : C(W,X)) (m : Measure W) [IsFiniteMeasure m] [m.Regular]

/-- A genuine neighborhood majorant for a moving atom; the majorant is not
only correct at the central point. -/
theorem radon_atom_small_neighborhood {ν : Measure X} [IsFiniteMeasure ν] [ν.Regular]
    {x : X} {r : ℝ} (hr : ν.real {x}<r) :
    ∃ (U : Set X) (f : C(X,ℝ)), IsOpen U ∧ x∈U ∧
      (∀ z,f z∈Icc (0:ℝ) 1) ∧ EqOn f 1 U ∧ (∫ z,f z ∂ν)<r := by
  have hrp : 0<r := measureReal_nonneg.trans_lt hr
  have hh : ν {x}<ENNReal.ofReal r := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top ν {x})]
    exact ENNReal.ofReal_lt_ofReal_iff hrp |>.2 hr
  obtain ⟨O,hxO,hO,hrO⟩ := isCompact_singleton.exists_isOpen_lt_of_lt _ hh
  obtain ⟨V,hxV,hVc,hVO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds (hxO (mem_singleton x)))
  obtain ⟨f,hfV,hfO,_,hfI⟩ := exists_continuous_one_zero_of_isCompact hVc.isCompact
    hO.isClosed_compl (disjoint_compl_right_iff_subset.mpr hVO)
  have hUpper : ENNReal.ofReal (∫ z,f z ∂ν)≤ν O :=
    integral_le_measure (fun z _=>(hfI z).2) (fun z hz=>(hfO hz).le)
  have hI : (∫ z,f z ∂ν)<r := by
    exact (ENNReal.ofReal_lt_ofReal_iff hrp).mp (hUpper.trans_lt hrO)
  refine ⟨interior V,f,isOpen_interior,mem_interior_iff_mem_nhds.mpr hxV,hfI,
    fun z hz=>hfV (interior_subset hz),hI⟩

theorem atomIntegral_lower_test {ν : Measure X} [IsFiniteMeasure ν]
    (H : Set X) {f : C(X,ℝ)} (hf : 0≤f) (hH : EqOn f 1 H) :
    ν.real H≤∫ x,f x ∂ν := by
  have he := (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).measure_le_integral
    (ae_of_all ν hf) (fun x hx=>(le_of_eq (hH hx).symm))
  have hn : 0≤∫ x,f x ∂ν := integral_nonneg hf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hn)

theorem compact_chart_moving_atom_upperSemi (hK : RadonKernelChartContinuous K) :
    UpperSemicontinuous (fun w=>(K w).real {p w}) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  obtain ⟨U,f,hU,hwU,hf,hEq,hr⟩ := radon_atom_small_neighborhood (show (K w).real {p w}<r from hw)
  have hCont := hK f
  have hOp : IsOpen ((p ⁻¹' U)∩((fun w=>∫ z,f z ∂K w) ⁻¹' Iio r)) :=
    (hU.preimage p.continuous).inter (isOpen_Iio.preimage hCont)
  apply mem_of_superset (hOp.mem_nhds (show w∈_ from ⟨hwU,hr⟩))
  rintro w' ⟨hw'U,hw'r⟩
  exact (atomIntegral_lower_test {p w'} (fun x=>(hf x).1) (by
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact hEq hw'U)).trans_lt hw'r

/-- A nonzero detected diagonal gives a positive compact sheet on which the
retained second coordinate is genuinely one-to-one. -/
theorem positive_moving_atom_has_compact_injective_sheet
    (q : W→Y) (hjoint : Injective (fun w=>(p w,q w))) (hKeq : ∀ w w',q w=q w'→K w=K w')
    (hK : RadonKernelChartContinuous K)
    (hPos : 0<m {w | 0<(K w).real {p w}}) :
    ∃ C : Set W,IsCompact C ∧ 0<m C ∧ InjOn q C := by
  classical
  let a (w : W) := (K w).real {p w}
  have haM : Measurable a := (compact_chart_moving_atom_upperSemi K p hK).measurable
  let S (t : ℚ) : Set W := {w | (t:ℝ)≤a w ∧ a w<2*(t:ℝ)}
  have hS (t : ℚ) : MeasurableSet (S t) := (measurableSet_le measurable_const haM).inter
    (measurableSet_lt haM measurable_const)
  let J := {t : ℚ // 0<t}
  have hcover : {w | 0<a w}⊆⋃ t : J,S t.val := by
    intro w hw
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show a w/2<a w by
      change 0<a w at hw
      linarith)
    have ht0 : (0:ℝ)<t := (half_pos (show 0<a w from hw)).trans ht
    exact mem_iUnion.mpr ⟨⟨t,by exact_mod_cast ht0⟩,ht'.le,by linarith⟩
  obtain ⟨t,ht⟩ : ∃ t : J,0<m (S t.val) := by
    by_contra! H
    have hnull (t : J) : m (S t.val)=0 := le_antisymm (H t) bot_le
    have hu : m (⋃ t : J,S t.val)=0 := measure_iUnion_null hnull
    exact hPos.ne' ((measure_mono hcover).trans_eq hu |>.antisymm bot_le)
  obtain ⟨B,hBS,hB,hPosB⟩ := (hS t.val).exists_lt_isCompact_of_ne_top (measure_ne_top _ _) ht
  have hlocal (w : B) : ∃ U : Set W,IsOpen U ∧ w.val∈U ∧ InjOn q (U∩S t.val) := by
    obtain ⟨O,f,hO,hwO,hf,hEq,hL⟩ := radon_atom_small_neighborhood (hBS w.prop).2
    let U := (p ⁻¹' O)∩((fun u=>∫ z,f z ∂K u) ⁻¹' Iio (2*(t.val:ℝ)))
    refine ⟨U,(hO.preimage p.continuous).inter (isOpen_Iio.preimage (hK f)),⟨hwO,hL⟩,?_⟩
    intro u hu v hv hq
    by_contra hne
    have hp : p u ≠ p v := by
      exact fun hh=>hne (hjoint (Prod.ext hh hq))
    have hequiv := hKeq u v hq
    have hpair : (K u).real ({p u}∪{p v})=a u+a v := by
      rw [measureReal_union (μ:=K u) (by simpa using hp) (measurableSet_singleton (p v))]
      change (K u).real {p u}+(K u).real {p v}=(K u).real {p u}+(K v).real {p v}
      rw [hequiv]
    have hF : EqOn f 1 ({p u}∪{p v}) := by
      rintro x (hx|hx)
      · rw [mem_singleton_iff.mp hx]
        exact hEq hu.1.1
      · rw [mem_singleton_iff.mp hx]
        exact hEq hv.1.1
    have hBound := atomIntegral_lower_test (ν:=K u) ({p u}∪{p v}) (fun x=>(hf x).1) hF
    rw [hpair] at hBound
    have hMu : (t.val:ℝ)≤a u := hu.2.1
    have hMv : (t.val:ℝ)≤a v := hv.2.1
    have hSmall : (∫ z,f z ∂K u)<2*(t.val:ℝ) := hu.1.2
    linarith
  choose U hUo hUw hUi using hlocal
  have hCoverB : B⊆⋃ w : B,U w := fun w hw=>mem_iUnion.mpr ⟨⟨w,hw⟩,hUw ⟨w,hw⟩⟩
  obtain ⟨F,hF⟩ := hB.elim_finite_subcover U hUo hCoverB
  obtain ⟨w,hw⟩ : ∃ w : B,0<m (U w∩S t.val) := by
    by_contra! H
    have hNull (w : B) : m (U w∩S t.val)=0 := le_antisymm (H w) bot_le
    have hsub : B⊆⋃ w : ↥F,U w.val∩S t.val := by
      intro z hz
      obtain ⟨w,hw⟩ := mem_iUnion.mp (hF hz)
      obtain ⟨hwF,hwU⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨w,hwF⟩,hwU,hBS hz⟩
    exact hPosB.ne' ((measure_mono hsub).trans_eq
      (measure_iUnion_null (fun w : ↥F=>hNull w.val)) |>.antisymm bot_le)
  obtain ⟨C,hC,hCC,hCP⟩ := ((hUo w).measurableSet.inter (hS t.val)).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) hw
  exact ⟨C,hCC,hCP,(hUi w).mono hC⟩

#print axioms positive_moving_atom_has_compact_injective_sheet
end PositiveMovingAtom
section DiagonalKernelDetection
universe ux uw
variable {W : Type uw} [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace X] [BorelSpace X]
variable (m : Measure W) [IsFiniteMeasure m] [m.Regular]
variable (K : W→Measure X) [∀ w,IsFiniteMeasure (K w)] [∀ w,(K w).Regular]

def compactTopologicalDiagonal (X : Type*) : Set (X×X) := {z | z.1=z.2}

theorem compactTopologicalDiagonal_compact :
    IsCompact (compactTopologicalDiagonal X) := (isClosed_eq continuous_fst continuous_snd).isCompact

/-- Integrating the physical chart kernel and testing the full Radon diagonal
recovers a positive set of actual moving atoms. -/
theorem compact_chart_detects_positive_moving_atoms (p : C(W,X))
    {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K)
    {c : ℝ} (hc : 0<c)
    (hTest : ∀ F : CompactRadonUpperTests (compactTopologicalDiagonal X),
      c≤∫ w,(∫ x,F.val (p w,x) ∂K w) ∂m) :
    0<m {w | 0<(K w).real {p w}} := by
  classical
  letI : MeasurableSpace (W×X) := borel _
  letI : BorelSpace (W×X) := ⟨rfl⟩
  letI : MeasurableSpace (X×X) := borel _
  letI : BorelSpace (X×X) := ⟨rfl⟩
  let Γ := compactRadonChartLaw K m hM hK
  letI : Γ.Regular := compactRadonChartLaw_regular K m hM hK
  letI : IsFiniteMeasure Γ := ⟨isCompact_univ.measure_lt_top⟩
  let q : C(W×X,X×X) := ⟨fun w=>(p w.1,w.2),(p.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let ν := Γ.map q
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  letI : ν.InnerRegular := Measure.InnerRegular.map_of_continuous q.continuous
  letI : ν.Regular := inferInstance
  let D := compactTopologicalDiagonal X
  have hD : IsCompact D := compactTopologicalDiagonal_compact
  have hV : ENNReal.ofReal c ≤ ν D := by
    rw [compactRadonIntegral_upperTests ν D hD]
    apply le_iInf
    intro F
    rw [integral_map q.continuous.measurable.aemeasurable F.val.continuous.aestronglyMeasurable]
    change ENNReal.ofReal c≤ENNReal.ofReal (∫ z,F.val.comp q z ∂Γ)
    rw [compactRadonChartLaw_integral K m hM hK]
    exact ENNReal.ofReal_le_ofReal (hTest F)
  have hDpos : 0<Γ (q ⁻¹' D) := by
    rw [←Measure.map_apply q.continuous.measurable hD.measurableSet]
    exact (ENNReal.ofReal_pos.mpr hc).trans_le hV
  have hQ : IsCompact (q ⁻¹' D) := (hD.isClosed.preimage q.continuous).isCompact
  rw [compact_radon_chart_law_compact K m hM hK _ hQ] at hDpos
  have hsection (w : W) : compactRadonSection (q ⁻¹' D) w={p w} := by
    ext x
    change p w=x ↔ x=p w
    exact eq_comm
  simp_rw [hsection] at hDpos
  by_contra! hnil
  have hnull : m {w | 0<(K w).real {p w}}=0 := le_antisymm hnil bot_le
  have hzero : ∀ᵐ w ∂m,K w {p w}=0 := by
    filter_upwards [ae_iff.mpr (show m {w | ¬ ¬0<(K w).real {p w}}=0 by simpa using hnull)] with w hw
    have hz : (K w).real {p w}=0 := le_antisymm (not_lt.mp hw) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff ((K w) {p w})).mp hz |>.resolve_right (measure_ne_top _ _)
  have huv := lintegral_congr_ae hzero
  simp only [lintegral_zero] at huv
  exact hDpos.ne' huv

#print axioms compact_chart_detects_positive_moving_atoms
end DiagonalKernelDetection
section CompactSheetForActualBanachEmbedding
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- Measure domination on actual compact source projections, at the exact
variation seminorm. The product measurable structure is full Borel. -/
theorem compact_diagonal_modulus_pullback_null
    [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (b : ℝ≥0)
    (Λ : C(X×Y,𝕜) →L[𝕜] 𝕜)
    (hBound : ∀ G : C(X×Y,𝕜),‖Λ G‖≤(b:ℝ)*∫ x,‖G.curry x‖ ∂μ)
    {C : Set X} (hC : IsCompact C) (hNull : μ C=0) :
    realOrComplexDualModulusMeasure Λ (Prod.fst ⁻¹' C)=0 := by
  let m := realOrComplexDualModulusMeasure Λ
  have contTest (f : C(X,ℝ)) (hf : 0≤f) :
      (∫ z,f z.1 ∂m)≤(b:ℝ)*(∫ x,f x ∂μ) := by
    let g : C(X×Y,ℝ) := f.comp ⟨Prod.fst,continuous_fst⟩
    have hg : 0≤g := fun z=>hf z.1
    change (∫ z,g z ∂m)≤_
    rw [realOrComplexDualModulusMeasure_integral Λ hg]
    apply csSup_le (realDualTestValues_nonempty Λ hg)
    rintro _ ⟨G,hG,rfl⟩
    have hNorm : ∀ x,‖G.curry x‖≤f x := fun x=>
      (ContinuousMap.norm_le _ (hf x)).mpr (fun y=>hG (x,y))
    exact (RCLike.re_le_norm _).trans ((hBound G).trans (mul_le_mul_of_nonneg_left
      (integral_mono (G.curry.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hNorm) b.coe_nonneg))
  change m (Prod.fst ⁻¹' C)=0
  by_contra h
  let ε : ℝ := m.real (Prod.fst ⁻¹' C)/((b:ℝ)+1)
  have hm : 0<m.real (Prod.fst ⁻¹' C) := ENNReal.toReal_pos h (measure_ne_top _ _)
  have hε : 0<ε := div_pos hm (by positivity)
  obtain ⟨O,hCO,hO,hSmall⟩ := hC.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (by rw [hNull]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨f,hfC,hfO,_,hfI⟩ := exists_continuous_one_zero_of_isCompact hC hO.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hCO)
  have hMass : m.real (Prod.fst ⁻¹' C)≤∫ z,f z.1 ∂m :=
    atomIntegral_lower_test (ν:=m) (f:=f.comp ⟨Prod.fst,continuous_fst⟩)
      (Prod.fst ⁻¹' C) (fun z=>(hfI z.1).1) (fun _ hz=>hfC hz)
  have hBig : ENNReal.ofReal (∫ x,f x ∂μ)≤μ O :=
    integral_le_measure (fun x _=>(hfI x).2) (fun _ hx=>(hfO hx).le)
  have hI : (∫ x,f x ∂μ)<ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp (hBig.trans_lt hSmall)
  have hT := hMass.trans (contTest f (fun z=>(hfI z).1))
  have hεeq : ε*((b:ℝ)+1)=m.real (Prod.fst ⁻¹' C) := div_mul_cancel₀ _ (by positivity)
  have hBI := mul_le_mul_of_nonneg_left hI.le b.coe_nonneg
  nlinarith

/-- A physical compact-injective chart of positive source-law mass produced
by a genuine real or complex Banach isomorphic embedding. -/
theorem compact_banach_embedding_has_positive_source_sheet
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] (b : ℝ≥0)
    (hT : Injective T) (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    ∃ A : Set (X×Y),IsCompact A ∧ 0<μ (Prod.fst '' A) ∧ InjOn Prod.snd A := by
  classical
  letI : MeasurableSpace (X×Y) := borel _
  letI : BorelSpace (X×Y) := ⟨rfl⟩
  obtain ⟨Λ,hΛ,hB⟩ := compact_banach_diagonal_hahn_banach T μ b hT hb
  let m := realOrComplexDualModulusMeasure Λ
  let δ : ℝ := 1/(2*(‖T‖+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδeq : δ*(2*(‖T‖+1))=1 := div_mul_cancel₀ _ (by positivity)
  let t (w : X×Y) : ℝ := (compactBanachVariationKernel T w.2).real univ
  have ht : Measurable t := by
    have h₁ := (compactBanachVariationKernel_lowerSemi T (f:=1)
      (show 0≤(1 : C(X,ℝ)) from fun _=>zero_le_one)).comp
      (continuous_snd : Continuous (Prod.snd : X×Y→Y))
    have hEq : (fun w : X×Y=>∫ x,(1 : C(X,ℝ)) x ∂compactBanachVariationKernel T w.2)=t := by
      funext w
      simp [t,integral_const]
    exact hEq ▸ h₁.measurable
  obtain ⟨W,hW,hTail,hCont⟩ := compact_radon_real_lusin m ht
    (ENNReal.ofReal_pos.mpr hδ).ne'
  letI : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let i : W→X×Y := Subtype.val
  let p : C(W,X) := ⟨fun w=>w.val.1,continuous_fst.comp continuous_subtype_val⟩
  let q : C(W,Y) := ⟨fun w=>w.val.2,continuous_snd.comp continuous_subtype_val⟩
  let m₀ := m.comap i
  obtain ⟨hF,hR⟩ := finiteRadon_comap_closedEmbedding m hW.isClosed.isClosedEmbedding_subtypeVal
  letI : IsFiniteMeasure m₀ := hF
  letI : m₀.Regular := hR
  let K (w : W) := compactBanachVariationKernel T (q w)
  have hK : RadonKernelChartContinuous K := compactBanachVariationKernel_chart T q hCont
  letI (w : W) : IsFiniteMeasure (K w) := by dsimp [K]; infer_instance
  letI (w : W) : (K w).Regular := by dsimp [K]; infer_instance
  have hmMap : m₀.map i=m.restrict W := by
    exact map_comap_subtype_coe hW.measurableSet m
  have hRealTail : m.real Wᶜ<δ := by
    have hTmp := (ENNReal.toReal_lt_toReal (measure_ne_top m _) ENNReal.ofReal_ne_top).2 hTail
    simpa only [ENNReal.toReal_ofReal hδ.le,measureReal_def] using hTmp
  have tailBound : ‖T‖*m.real Wᶜ ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_left hRealTail.le (norm_nonneg T)
    nlinarith
  have hTest (F : CompactRadonUpperTests (compactTopologicalDiagonal X)) :
      (1/2:ℝ)≤∫ w,(∫ x,F.val (p w,x) ∂K w) ∂m₀ := by
    let F𝕜 : C(X×X,𝕜) := ⟨fun z=>(F.val z:𝕜),RCLike.continuous_ofReal.comp F.val.continuous⟩
    let G := compactBanachDiagonalAction T F𝕜
    have hOne : (1:ℝ)≤∫ z,‖G z‖ ∂m := by
      have hh := realOrComplexDualModulusMeasure_controls Λ G
      have he : Λ G=1 := by
        rw [hΛ]
        have hc : (fun x : X=>F𝕜 (x,x))=1 :=
          funext (fun x=>by
            change (F.val (x,x):𝕜)=1
            rw [F.prop.2 (show (x,x)∈compactTopologicalDiagonal X from rfl)]
            simp)
        rw [hc]
        change (∫ _ : X,(1:𝕜) ∂μ)=1
        simp [integral_const]
      simpa [he] using hh
    have hG : Integrable (fun z=>‖G z‖) m :=
      G.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hTailBound : (∫ z,‖G z‖ ∂m.restrict Wᶜ)≤1/2 := by
      refine (integral_mono (hG.mono_measure Measure.restrict_le_self) (integrable_const ‖T‖) ?_).trans ?_
      · intro z
        have hF𝕜 : ‖F𝕜.curry z.1‖≤1 := (ContinuousMap.norm_le _ zero_le_one).mpr
          (fun x=>by
            change ‖(F.val (z.1,x):𝕜)‖≤1
            rw [RCLike.norm_of_nonneg (F.prop.1 (z.1,x)).1]
            exact (F.prop.1 (z.1,x)).2)
        change ‖compactBanachDiagonalAction T F𝕜 (z.1,z.2)‖≤‖T‖
        rw [compactBanachDiagonalAction_apply]
        exact ((T (F𝕜.curry z.1)).norm_coe_le_norm z.2).trans
          ((T.le_opNorm (F𝕜.curry z.1)).trans (by
            simpa using mul_le_mul_of_nonneg_left hF𝕜 (norm_nonneg T)))
      · simpa [integral_const,measureReal_def,Measure.restrict_apply, mul_comm] using tailBound
    have hDecomp := integral_add_measure (hG.mono_measure (Measure.restrict_le_self (s:=W)))
      (hG.mono_measure (Measure.restrict_le_self (s:=Wᶜ)))
    rw [Measure.restrict_add_restrict_compl hW.measurableSet] at hDecomp
    have hHalf : (1/2:ℝ)≤∫ z,‖G z‖ ∂m.restrict W := by linarith
    have hMapIntegral := (MeasurableEmbedding.subtype_coe hW.measurableSet).integral_map
      (μ:=m₀) (fun z=>‖G z‖)
    change (∫ z,‖G z‖ ∂m₀.map i)=∫ w,‖G (i w)‖ ∂m₀ at hMapIntegral
    rw [hmMap] at hMapIntegral
    rw [hMapIntegral] at hHalf
    refine hHalf.trans (integral_mono
      ((G.continuous.comp continuous_subtype_val).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ?_ ?_)
    · let Fg : C(W×X,ℝ) := F.val.comp ⟨fun z=>(p z.1,z.2),
          (p.continuous.comp continuous_fst).prodMk continuous_snd⟩
      exact (compact_radon_chart_continuous_integral K
        (fun w=>compactBanachVariationKernel_mass T (q w)) hK Fg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro w
      have hh := realOrComplexDualModulusMeasure_controls
        (compactBanachEvaluationDual T (q w)) (F𝕜.curry (p w))
      change ‖compactBanachDiagonalAction T F𝕜 (p w,q w)‖≤∫ x,F.val (p w,x) ∂K w
      rw [compactBanachDiagonalAction_apply]
      refine (le_of_eq (congrArg norm (compactBanachEvaluationDual_apply T (q w) (F𝕜.curry (p w)))).symm).trans
        (hh.trans_eq ?_)
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>RCLike.norm_of_nonneg (F.prop.1 (p w,x)).1)
  have hPos := compact_chart_detects_positive_moving_atoms m₀ K p
    (fun w=>compactBanachVariationKernel_mass T (q w)) hK (by norm_num : (0:ℝ)<1/2) hTest
  obtain ⟨A₀,hA₀,hPA₀,hQi⟩ := positive_moving_atom_has_compact_injective_sheet K p m₀ q
    (fun x y h=>Subtype.ext h) (fun x y h=>congrArg (compactBanachVariationKernel T) h) hK hPos
  let A := i '' A₀
  have hA : IsCompact A := hA₀.image continuous_subtype_val
  refine ⟨A,hA,?_,?_⟩
  · by_contra! H
    have hNull : μ (Prod.fst '' A)=0 := le_antisymm H bot_le
    have h := compact_diagonal_modulus_pullback_null μ b Λ hB (hA.image continuous_fst) hNull
    have ha : 0<m A := by
      have hM : m₀ A₀ = m A := by
        exact Measure.comap_apply i (MeasurableEmbedding.subtype_coe hW.measurableSet).injective
          (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image' _ hA₀.measurableSet
      rwa [←hM]
    exact ha.ne' (le_antisymm ((measure_mono (show A⊆Prod.fst ⁻¹' (Prod.fst '' A) from
      fun z hz=>mem_image_of_mem _ hz)).trans_eq h) bot_le)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg i (hQi hx hy hxy)

#print axioms compact_banach_embedding_has_positive_source_sheet
end CompactSheetForActualBanachEmbedding
section PositiveCompactSheet
universe uj ul
variable {I : Type uj} {L : Type ul}
variable [TopologicalSpace L] [T2Space L]

/-- The precise topological implication consumed by both printed cube
applications. This is not an assertion that such a chart exists. -/
theorem compact_haar_sheet_surjects_onto_coin_tail
    {A : Set ((I→Fin 2)×L)} (hA : IsCompact A)
    (hInj : Set.InjOn Prod.snd A) (hPos : 0<fairCoinCubeHaar I (Prod.fst '' A)) :
    ∃ J : Set I,J.Countable ∧
      ∃ S : Set L,IsCompact S ∧ ∃ f : C(S,{j : I // j∈Jᶜ}→Fin 2), Surjective f := by
  classical
  obtain ⟨J,hJ,u,hu⟩ := printed_positive_compact_subset_coin_contains_tail
    (hA.image continuous_fst) hPos
  let V : Set (I→Fin 2) := {x | ∀ j : J,x j.val=u j}
  have hV : IsClosed V := by
    have he : V=⋂j : J,{x : I→Fin 2 | x j.val=u j} := by ext x; simp [V]
    rw [he]
    exact isClosed_iInter (fun j=>isClosed_eq (continuous_apply j.val) continuous_const)
  let B := A∩((Prod.fst : (I→Fin 2)×L→I→Fin 2) ⁻¹' V)
  have hB : IsCompact B := hA.inter_right (hV.preimage continuous_fst)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let q : B→L := fun b=>b.val.2
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hqi : Injective q := fun a b hab=>Subtype.ext (hInj a.prop.1 b.prop.1 hab)
  let S := range q
  let e : B ≃ₜ S := (hq.isClosedEmbedding hqi).isEmbedding.toHomeomorph
  let f : C(S,{j : I // j∈Jᶜ}→Fin 2) :=
    ⟨fun z j=>(e.symm z).val.1 j.val, continuous_pi (fun j=>
      (continuous_apply j.val).comp (continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous)))⟩
  refine ⟨J,hJ,S,isCompact_range hq,f,?_⟩
  intro z
  let x (i : I) : Fin 2 := if h : i∈J then u ⟨i,h⟩ else z ⟨i,h⟩
  have hx : x∈V := fun j=>by dsimp [x]; rw [dite_eq_left j.prop]
  obtain ⟨b,hb,hbx⟩ := hu hx
  let b' : B := ⟨b,hb,by change b.1∈V; rwa [hbx]⟩
  refine ⟨e b',?_⟩
  funext j
  change (e.symm (e b')).val.1 j.val=z j
  rw [e.symm_apply_apply]
  change b.1 j.val=z j
  rw [hbx]
  dsimp [x]
  rw [dite_eq_right j.prop]

theorem compact_haar_sheet_surjects_onto_equinumerous_coin
    [Uncountable I] {A : Set ((I→Fin 2)×L)} (hA : IsCompact A)
    (hInj : Set.InjOn Prod.snd A) (hPos : 0<fairCoinCubeHaar I (Prod.fst '' A)) :
    ∃ S : Set L,IsCompact S ∧ ∃ f : C(S,I→Fin 2), Surjective f := by
  obtain ⟨J,hJ,S,hS,f,hf⟩ := compact_haar_sheet_surjects_onto_coin_tail hA hInj hPos
  have hCard : Cardinal.mk ↥J < Cardinal.mk I :=
    (Cardinal.mk_le_aleph0_iff.mpr hJ.to_subtype).trans_lt
      (Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable I›)
  let eq : {j : I // j∈Jᶜ} ≃ I :=
    Classical.choice (Cardinal.eq.mp (Cardinal.mk_compl_of_infinite J hCard))
  let g : C(S,I→Fin 2) :=
    ⟨fun x j=>f x (eq.symm j),continuous_pi (fun j=>(continuous_apply (eq.symm j)).comp f.continuous)⟩
  refine ⟨S,hS,g,?_⟩
  intro x
  obtain ⟨s,hs⟩ := hf (x ∘ eq)
  exact ⟨s,funext (fun j=>by change f s (eq.symm j)=x j; rw [hs,comp_apply,eq.apply_symm_apply])⟩

#print axioms compact_haar_sheet_surjects_onto_equinumerous_coin
end PositiveCompactSheet
section CountableTightness
universe uc ud
variable {X : Type uc} {Y : Type ud} [TopologicalSpace X] [TopologicalSpace Y]

def HasCountableTightness (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (x : X), x∈closure A → ∃ B : Set X,B⊆A ∧ B.Countable ∧ x∈closure B

theorem countableTightness_of_compact_surjection [CompactSpace X] [T2Space Y]
    (f : C(X,Y)) (hf : Surjective f) (hX : HasCountableTightness X) :
    HasCountableTightness Y := by
  intro A y hy
  have hcl : IsClosed (f '' closure (f ⁻¹' A)) :=
    (isClosed_closure.isCompact.image f.continuous).isClosed
  have hsub : A⊆f '' closure (f ⁻¹' A) := by
    intro a ha
    obtain ⟨x,rfl⟩ := hf a
    exact ⟨x,subset_closure ha,rfl⟩
  obtain ⟨x,hx,rfl⟩ := closure_minimal hsub hcl hy
  obtain ⟨B,hB,hcount,hxB⟩ := hX _ _ hx
  exact ⟨f '' B,by rintro _ ⟨z,hz,rfl⟩; exact hB hz,hcount.image f,
    image_closure_subset_closure_image f.continuous ⟨x,hxB,rfl⟩⟩

theorem countably_supported_real_subspace_tight
    {I : Type*} (A : Set (I→ℝ)) (x : I→ℝ) (hx : x∈closure A)
    (hxCount : (Function.support x).Countable)
    (hA : ∀ a∈A,(Function.support a).Countable) :
    ∃ B : Set (I→ℝ), B⊆A ∧ B.Countable ∧ x∈closure B := by
  classical
  have pickExists (F : Finset I) (n : ℕ) :
      ∃ a : A, ∀ i∈F,dist (a.val i) (x i)<1/((n:ℝ)+1) := by
    let U := (F : Set I).pi (fun i=>Metric.ball (x i) (1/((n:ℝ)+1)))
    have hU : IsOpen U := isOpen_set_pi F.finite_toSet (fun _ _=>Metric.isOpen_ball)
    have hxU : x∈U := fun i _=>Metric.mem_ball_self (by positivity)
    obtain ⟨a,haU,haA⟩ := mem_closure_iff.mp hx U hU hxU
    exact ⟨⟨a,haA⟩,haU⟩
  let a (F : Finset I) (n : ℕ) := Classical.choose (pickExists F n)
  have ha (F : Finset I) (n : ℕ) := Classical.choose_spec (pickExists F n)
  let next (S : Set I) := S ∪ ⋃ (F : Finset S) (n : ℕ),
    Function.support (a (F.map ⟨Subtype.val,Subtype.val_injective⟩) n).val
  let S : ℕ→Set I := Nat.rec (Function.support x) (fun _ s=>next s)
  have hstep (n : ℕ) : S n ⊆ S (n+1) := subset_union_left
  have hmono : Monotone S := monotone_nat_of_le_succ hstep
  have hcount (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact hxCount
    | succ n ih =>
      letI : Countable ↥(S n) := ih.to_subtype
      exact ih.union <| countable_iUnion (fun F=>countable_iUnion (fun k=>hA _ (a
        (F.map ⟨Subtype.val,Subtype.val_injective⟩) k).prop))
  let Sall := ⋃ n,S n
  let B := ⋃ (n : ℕ) (F : Finset ↥(S n)),range (fun k=>(a
    (F.map ⟨Subtype.val,Subtype.val_injective⟩) k).val)
  have hB : B⊆A := by
    rintro z hz
    rcases mem_iUnion.mp hz with ⟨n,hz⟩
    rcases mem_iUnion.mp hz with ⟨F,k,rfl⟩
    exact (a _ k).prop
  have hBc : B.Countable := by
    apply countable_iUnion
    intro n
    letI : Countable ↥(S n) := (hcount n).to_subtype
    letI : Countable (Finset ↥(S n)) := @Finset.countable ↥(S n) ((hcount n).to_subtype)
    change (⋃ F : Finset ↥(S n), range (fun k : ℕ=>(a
      (F.map (Embedding.subtype (·∈S n))) k).val)).Countable
    exact countable_iUnion (fun _=>countable_range _)
  have hsupport (z : I→ℝ) (hz : z∈B) : Function.support z⊆Sall := by
    rcases mem_iUnion.mp hz with ⟨n,hz⟩
    rcases mem_iUnion.mp hz with ⟨F,k,rfl⟩
    intro i hi
    apply mem_iUnion.mpr
    refine ⟨n+1,Or.inr ?_⟩
    exact mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨k,hi⟩⟩
  refine ⟨B,hB,hBc,mem_closure_iff.mpr ?_⟩
  intro O hO hxO
  have hBasis := isTopologicalBasis_pi
    (fun _ : I=>TopologicalSpace.isTopologicalBasis_opens (α:=ℝ))
  obtain ⟨_,⟨U,F,hU,rfl⟩,hxU,hUO⟩ := hBasis.exists_subset_of_mem_open hxO hO
  let G := F.filter (·∈Sall)
  have hGs : ∃ n,∀ i∈G,i∈S n := by
    have hf : ∀ i ∈ G, ∃ n,i∈S n := fun i hi=>
      mem_iUnion.mp (Finset.mem_filter.mp hi).2
    choose j hj using hf
    use G.attach.sup (fun i=>j i.val i.prop)
    intro i hi
    exact hmono (Finset.le_sup (s:=G.attach) (f:=fun i=>j i.val i.prop)
      (Finset.mem_attach G ⟨i,hi⟩)) (hj i hi)
  obtain ⟨n,hn⟩ := hGs
  let emb : ↥G ↪ ↥(S n) := ⟨fun i=>⟨i.val,hn i.val i.prop⟩,
    fun _ _ h=>Subtype.ext (congrArg (fun k : ↥(S n)=>k.val) h)⟩
  let G' : Finset ↥(S n) := G.attach.map emb
  have hGmap : G'.map (Embedding.subtype (·∈S n)) = G := by
    change (G.attach.map emb).map _=G
    rw [Finset.map_map]
    exact Finset.attach_map_val
  have uniformRadius (F' : Finset I) :
      (∀ i ∈ F', ∃ ε : ℝ,0<ε ∧ Metric.ball (x i) ε⊆U i) →
      ∃ ε : ℝ,0<ε ∧ ∀ i∈F',Metric.ball (x i) ε⊆U i := by
    induction F' using Finset.induction with
    | empty => exact fun _=>⟨1,zero_lt_one,by simp⟩
    | @insert i F hi ih =>
      intro per
      obtain ⟨ε,hε,hF⟩ := ih (fun j hj=>per j (Finset.mem_insert_of_mem hj))
      obtain ⟨δ,hδ,hiU⟩ := per i (Finset.mem_insert_self i F)
      refine ⟨min ε δ,lt_min hε hδ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hiU
      · exact (Metric.ball_subset_ball (min_le_left _ _)).trans (hF j hj)
  obtain ⟨ε,hε,hsmall⟩ := uniformRadius F
    (fun i hi=>Metric.isOpen_iff.mp (Set.mem_ofPred_eq.mp (hU i hi)) _ (hxU i hi))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  let y := (a (G'.map ⟨Subtype.val,Subtype.val_injective⟩) k).val
  have hyB : y∈B := mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨G',k,rfl⟩⟩
  have hyU : y∈(F : Set I).pi U := by
    intro i hi
    by_cases h : i∈Sall
    · exact hsmall i hi ((ha _ k i (by change i∈G'.map (Embedding.subtype (·∈S n)); rw [hGmap]; exact Finset.mem_filter.mpr ⟨hi,h⟩)).trans hk)
    · have hxi : x i=0 := notMem_support.mp (fun hxi=>h (mem_iUnion.mpr ⟨0,hxi⟩))
      have hyi : y i=0 := notMem_support.mp (fun hyi=>h (hsupport y hyB hyi))
      rw [hyi,←hxi]
      exact hxU i hi
  exact ⟨y,hUO hyU,hyB⟩

end CountableTightness
section CorsonTopologicalConsequence
universe ui ul uZ
variable {I : Type ui} {L : Type ul} [TopologicalSpace L] [T2Space L]

/-- Literal Corson presentation: an embedding into a real sigma-product,
with countable nonzero support for every point. -/
def IsCorsonPresentation {L : Type*} [TopologicalSpace L] (ι : Type*) : Prop :=
  ∃ e : C(L,ι→ℝ), Topology.IsEmbedding e ∧ ∀ x,(Function.support (e x)).Countable

/-- Countable tightness in any subspace of an actual Corson space. -/
theorem corsonPresentation_tight_subtype {ι : Type uZ}
    (h : IsCorsonPresentation (L:=L) ι) (S : Set L) : HasCountableTightness S := by
  obtain ⟨f,hf,hsupport⟩ := h
  let g : S→ι→ℝ := f ∘ Subtype.val
  have hg : Topology.IsEmbedding g := hf.comp Topology.IsEmbedding.subtypeVal
  intro A x hx
  have hxe : g x∈closure (g '' A) :=
    image_closure_subset_closure_image hg.continuous ⟨x,hx,rfl⟩
  obtain ⟨B,hB,hcount,hxc⟩ := countably_supported_real_subspace_tight (g '' A) (g x)
    hxe (hsupport x.val) (by rintro _ ⟨a,_,rfl⟩; exact hsupport a.val)
  have heq : g '' (g ⁻¹' B)=B := image_preimage_eq_of_subset (hB.trans (image_subset_range _ _))
  refine ⟨g ⁻¹' B, ?_,hcount.preimage hg.injective,?_⟩
  · intro z hz
    obtain ⟨a,ha,haz⟩ := hB hz
    exact hg.injective haz ▸ ha
  · rw [hg.closure_eq_preimage_closure_image,heq]
    exact hxc

theorem uncountable_coin_cube_not_countableTight [Uncountable I] :
    ¬HasCountableTightness (I→Fin 2) := by
  classical
  intro h
  let A : Set (I→Fin 2) := {x | (Function.support x).Finite}
  let x : I→Fin 2 := fun _=>1
  have hx : x∈closure A := by
    refine mem_closure_iff.mpr ?_
    intro O hO hxO
    have hBasis := isTopologicalBasis_pi
      (fun _ : I=>isTopologicalBasis_singletons (Fin 2))
    obtain ⟨_,⟨U,F,_,rfl⟩,hxU,hUO⟩ := hBasis.exists_subset_of_mem_open hxO hO
    let y (i : I) : Fin 2 := if i∈F then 1 else 0
    refine ⟨y,hUO (fun i hi=>?_),(F.finite_toSet.subset ?_)⟩
    · have hy : y i=x i := by exact ite_eq_left (show i∈F from hi)
      rw [hy]
      exact hxU i hi
    · intro i hi
      by_contra hnot
      exact hi (ite_eq_right hnot)
  obtain ⟨B,hB,hBc,hxB⟩ := h A x hx
  let C : Set I := ⋃ y : B,Function.support y.val
  letI : Countable ↥B := hBc.to_subtype
  have hCc : C.Countable := countable_iUnion (fun y=> (hB y.prop).countable)
  have hCne : C≠univ := by
    intro H
    exact not_countable (countable_univ_iff.mp (H ▸ hCc))
  obtain ⟨i,hi⟩ := Set.nonempty_compl.mpr hCne
  let O : Set (I→Fin 2) := (fun z : I→Fin 2=>z i) ⁻¹' {1}
  have hO : IsOpen O := (isOpen_discrete _).preimage (continuous_apply i)
  have hxO : x∈O := rfl
  obtain ⟨z,hzO,hzB⟩ := mem_closure_iff.mp hxB O hO hxO
  exact hi (mem_iUnion.mpr ⟨⟨z,hzB⟩,by
    have hz : z i=1 := hzO
    change z i≠0
    rw [hz]
    decide⟩)

/-- The conditional bridge is separate from genuine existence of a measured
compact sheet for a Banach-space embedding. -/
theorem corson_excludes_positive_haar_compact_sheet
    [Uncountable I] {ι : Type uZ} (hL : IsCorsonPresentation (L:=L) ι)
    {A : Set ((I→Fin 2)×L)} (hA : IsCompact A) (hq : Set.InjOn Prod.snd A) :
    fairCoinCubeHaar I (Prod.fst '' A)=0 := by
  by_contra h
  obtain ⟨S,hS,f,hf⟩ := compact_haar_sheet_surjects_onto_equinumerous_coin hA hq
    (pos_iff_ne_zero.mpr h)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact uncountable_coin_cube_not_countableTight
    (countableTightness_of_compact_surjection f hf (corsonPresentation_tight_subtype hL S))

#print axioms corson_excludes_positive_haar_compact_sheet
end CorsonTopologicalConsequence
section PrintedMarciszewskiPlebanek
universe uk ui ul uZ
variable {𝕜 : Type uk} [RCLike 𝕜] {I : Type ui} [Uncountable I]
variable {L : Type ul} [TopologicalSpace L] [CompactSpace L] [T2Space L]

theorem corson_excludes_banach_embedding_of_uncountable_coin_cube {ι : Type uZ}
    (hL : IsCorsonPresentation (L:=L) ι) :
    ¬ ∃ T : C(I→Fin 2,𝕜) →L[𝕜] C(L,𝕜),∃ b : ℝ≥0,
      ∀ f, ‖f‖≤(b:ℝ)*‖T f‖ := by
  rintro ⟨T,b,hb⟩
  have hInj : Injective T := by
    intro f g hfg
    have H := hb (f-g)
    rw [map_sub,hfg,sub_self,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  letI : MeasurableSpace (I→Fin 2) := borel _
  letI : BorelSpace (I→Fin 2) := ⟨rfl⟩
  obtain ⟨A,hA,hμ,hq⟩ := compact_banach_embedding_has_positive_source_sheet T
    (fairCoinCubeHaar I) b hInj hb
  exact hμ.ne' (corson_excludes_positive_haar_compact_sheet hL hA hq)

/-- Corollary 11.9.6: actual continuous real or complex Banach functions on
the cube indexed by the first uncountable ordinal cannot be isomorphically
embedded in the continuous functions on any Corson compact. The norm lower
bound is equivalent to bounded inverse on the image. -/
theorem printed_marciszewski_plebanek_problem_4_1 {ι : Type uZ}
    (hL : IsCorsonPresentation (L:=L) ι) :
    ¬ ∃ T : C((Ordinal.ToType (Ordinal.omega 1))→Fin 2,𝕜) →L[𝕜] C(L,𝕜),
      ∃ b : ℝ≥0, ∀ f, ‖f‖≤(b:ℝ)*‖T f‖ := by
  letI : Uncountable (Ordinal.ToType (Ordinal.omega 1)) := by
    apply Cardinal.aleph0_lt_mk_iff.mp
    rw [Cardinal.mk_toType,Ordinal.card_omega]
    exact Cardinal.aleph0_lt_aleph_one
  exact corson_excludes_banach_embedding_of_uncountable_coin_cube hL

#print axioms printed_marciszewski_plebanek_problem_4_1
end PrintedMarciszewskiPlebanek
end
end InvariantsAndUniversality.MeasureGeometry
