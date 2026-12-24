module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.SpectralStraightening

set_option maxHeartbeats 2500000

def coordinateDenom (a x : ℝ) : ℝ := Real.sqrt (1+(a*x)^2)

def coordinateVector (a x : ℝ) : Bool→ℝ :=
  fun b => if b then a*x/coordinateDenom a x else 1/coordinateDenom a x

def coordinateDot (a x y : ℝ) : ℝ :=
  coordinateVector a x false * coordinateVector a y false +
  coordinateVector a x true * coordinateVector a y true

theorem coordinateDenom_pos (a x : ℝ) : 0 < coordinateDenom a x := by
  unfold coordinateDenom
  exact Real.sqrt_pos.2 (by positivity)

theorem coordinateDenom_sq (a x : ℝ) : coordinateDenom a x ^ 2=1+(a*x)^2 := by
  exact Real.sq_sqrt (by positivity)

theorem coordinateDot_formula (a x y : ℝ) :
    coordinateDot a x y=(1+(a*x)*(a*y))/(coordinateDenom a x*coordinateDenom a y) := by
  simp only [coordinateDot, coordinateVector, Bool.false_eq_true, ↓reduceIte]
  ring

theorem coordinateDot_self (a x : ℝ) : coordinateDot a x x=1 := by
  rw [coordinateDot_formula,←sq (a*x),←coordinateDenom_sq a x,pow_two]
  exact div_self (by exact mul_ne_zero (coordinateDenom_pos a x).ne' (coordinateDenom_pos a x).ne')

theorem coordinateDot_nonneg {a x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0≤coordinateDot a x y := by
  rw [coordinateDot_formula,show a*x*(a*y)=a^2*x*y by ring]
  exact div_nonneg (by positivity) (mul_nonneg (coordinateDenom_pos a x).le (coordinateDenom_pos a y).le)

theorem coordinateDot_defect (a x y : ℝ) :
    (1-coordinateDot a x y)*(1+coordinateDot a x y)*
      ((1+(a*x)^2)*(1+(a*y)^2))=a^2*(x-y)^2 := by
  have hDenom : (coordinateDenom a x*coordinateDenom a y)^2 =
      (1+(a*x)^2)*(1+(a*y)^2) := by
    rw [mul_pow,coordinateDenom_sq,coordinateDenom_sq]
  rw [coordinateDot_formula,←hDenom]
  field_simp [ne_of_gt (coordinateDenom_pos a x),ne_of_gt (coordinateDenom_pos a y)]
  linear_combination (1+(a*y)^2)*coordinateDenom_sq a x+
    coordinateDenom a x^2*coordinateDenom_sq a y

theorem coordinateDot_bounds {a x y : ℝ}
    (ha : a∈Icc 0 1) (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    coordinateDot a x y∈Icc 0 1 ∧
      a^2*(x-y)^2/8≤1-coordinateDot a x y ∧
      1-coordinateDot a x y≤a^2*(x-y)^2 := by
  let d := coordinateDot a x y
  let A := 1+(a*x)^2
  let B := 1+(a*y)^2
  have hd : 0≤d := coordinateDot_nonneg hx.1 hy.1
  have haX : a*x∈Icc 0 1 := ⟨mul_nonneg ha.1 hx.1,(mul_le_mul_of_nonneg_right ha.2 hx.1).trans (by simpa using hx.2)⟩
  have haY : a*y∈Icc 0 1 := ⟨mul_nonneg ha.1 hy.1,(mul_le_mul_of_nonneg_right ha.2 hy.1).trans (by simpa using hy.2)⟩
  have hA : A∈Icc 1 2 := ⟨by dsimp [A]; linarith [sq_nonneg (a*x)],by dsimp [A]; nlinarith [mul_nonneg haX.1 (sub_nonneg.mpr haX.2)]⟩
  have hB : B∈Icc 1 2 := ⟨by dsimp [B]; linarith [sq_nonneg (a*y)],by dsimp [B]; nlinarith [mul_nonneg haY.1 (sub_nonneg.mpr haY.2)]⟩
  have hcore : (1-d)*((1+d)*(A*B))=a^2*(x-y)^2 := by
    simpa [d,A,B, mul_assoc] using coordinateDot_defect a x y
  have hAB : A*B∈Icc 1 4 := ⟨by
    simpa using mul_le_mul hA.1 hB.1 (by norm_num : (0:ℝ)≤1) (zero_le_one.trans hA.1),
    by convert mul_le_mul hA.2 hB.2 (zero_le_one.trans hB.1) (by norm_num : (0:ℝ)≤2) using 1; norm_num⟩
  have hD : 1≤(1+d)*(A*B) := by
    simpa using mul_le_mul (show (1:ℝ)≤1+d by linarith) hAB.1
      (by norm_num : (0:ℝ)≤1) (by linarith : 0≤1+d)
  have he : 0≤1-d := nonneg_of_mul_nonneg_left (by rw [hcore]; positivity) (by linarith)
  have hD' : (1+d)*(A*B)≤8 := by
    convert mul_le_mul (show 1+d≤2 by linarith) hAB.2
      (zero_le_one.trans hAB.1) (by norm_num : (0:ℝ)≤2) using 1; norm_num
  refine ⟨⟨hd,by linarith⟩,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hD' he
    rw [hcore] at hh
    linarith
  · have hh := mul_le_mul_of_nonneg_left hD he
    rw [hcore] at hh
    linarith


def FeatureIndex : ℕ→Type
  | 0 => Unit
  | n+1 => Bool × FeatureIndex n

instance featureIndexFintype : (n : ℕ) → Fintype (FeatureIndex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    let _ := featureIndexFintype n
    exact inferInstanceAs (Fintype (Bool×FeatureIndex n))

def tapeFeature (a : ℝ) (p : ℕ→ℝ) : (n : ℕ)→FeatureIndex n→ℝ
  | 0,_ => 1
  | n+1,⟨b,k⟩ => coordinateVector a (p n) b * tapeFeature a p n k

def tapeKernel (a : ℝ) (p q : ℕ→ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => coordinateDot a (p n) (q n) * tapeKernel a p q n

theorem tapeFeature_dot (a : ℝ) (p q : ℕ→ℝ) (n : ℕ) :
    (∑ i : FeatureIndex n,tapeFeature a p n i*tapeFeature a q n i)=tapeKernel a p q n := by
  induction n with
  | zero =>
    change (∑ _ : Unit, (1:ℝ) *1)=1
    simp
  | succ n hn =>
    change (∑ i : Bool×FeatureIndex n,
      (coordinateVector a (p n) i.1*tapeFeature a p n i.2)*
      (coordinateVector a (q n) i.1*tapeFeature a q n i.2))=
        coordinateDot a (p n) (q n)*tapeKernel a p q n
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ b : Bool,(coordinateVector a (p n) b*coordinateVector a (q n) b)*
            (∑ k : FeatureIndex n,tapeFeature a p n k*tapeFeature a q n k) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hn,←Finset.sum_mul,Fintype.sum_bool,coordinateDot,add_comm]

theorem tapeKernel_self (a : ℝ) (p : ℕ→ℝ) (n : ℕ) :
    tapeKernel a p p n=1 := by
  induction n with
  | zero => rfl
  | succ n hn => rw [tapeKernel,coordinateDot_self,hn,mul_one]

theorem tapeFeature_squared_distance (a : ℝ) (p q : ℕ→ℝ) (n : ℕ) :
    (∑ i : FeatureIndex n,(tapeFeature a p n i-tapeFeature a q n i)^2)=
      2*(1-tapeKernel a p q n) := by
  calc
    _ = ∑ i : FeatureIndex n,
      (tapeFeature a p n i*tapeFeature a p n i+
      tapeFeature a q n i*tapeFeature a q n i-
      2*(tapeFeature a p n i*tapeFeature a q n i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        tapeFeature_dot,tapeFeature_dot,tapeFeature_dot,tapeKernel_self,tapeKernel_self]
      ring

theorem coordinateVector_bounds {a x : ℝ} (ha : 0≤a) (hx : 0≤x) (i : Bool) :
    coordinateVector a x i∈Icc 0 1 := by
  have hD := coordinateDenom_pos a x
  have hs := coordinateDenom_sq a x
  cases i <;> simp only [coordinateVector, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨div_nonneg zero_le_one hD.le,(div_le_one hD).2 (by nlinarith [sq_nonneg (a*x)])⟩
  · exact ⟨div_nonneg (mul_nonneg ha hx) hD.le,(div_le_one hD).2 (by nlinarith)⟩

theorem tapeFeature_bounds {a : ℝ} (ha : 0≤a) {p : ℕ→ℝ} (hp : ∀ n, 0≤p n)
    (n : ℕ) (i : FeatureIndex n) : tapeFeature a p n i∈Icc 0 1 := by
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n hn =>
    obtain ⟨b,k⟩ := i
    obtain ⟨h0,h1⟩ := coordinateVector_bounds ha (hp n) b
    obtain ⟨g0,g1⟩ := hn k
    exact ⟨mul_nonneg h0 g0,by simpa [tapeFeature] using mul_le_mul h1 g1 g0 zero_le_one⟩

theorem tapeFeature_measurable {W : Type*} [MeasurableSpace W] (a : ℝ) {p : ℕ→W→ℝ}
    (hp : ∀ n,Measurable (p n)) (n : ℕ) (i : FeatureIndex n) :
    Measurable (fun w=>tapeFeature a (fun k=>p k w) n i) := by
  induction n with
  | zero =>
    change Measurable (fun _ : W=>(1:ℝ))
    exact measurable_const
  | succ n hn =>
    obtain ⟨b,i⟩ := i
    have hC : Measurable (coordinateVector a · b) := by
      cases b <;> simp only [coordinateVector,coordinateDenom,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    exact (hC.comp (hp n)).mul (hn i)

theorem tapeKernel_defect_monotone {a : ℝ} (ha : a∈Icc 0 1) {p q : ℕ→ℝ}
    (hp : ∀ n,p n∈Icc 0 1) (hq : ∀ n,q n∈Icc 0 1) :
    (∀ n,tapeKernel a p q n∈Icc 0 1) ∧ Monotone (fun n=>1-tapeKernel a p q n) := by
  have H (n : ℕ) := (coordinateDot_bounds ha (hp n) (hq n)).1
  have T : ∀ n,tapeKernel a p q n∈Icc 0 1 := by
    intro n
    induction n with
    | zero => exact ⟨zero_le_one,le_rfl⟩
    | succ n hn =>
      exact ⟨mul_nonneg (H n).1 hn.1,by simpa [tapeKernel] using mul_le_mul (H n).2 hn.2 hn.1 zero_le_one⟩
  refine ⟨T,monotone_nat_of_le_succ ?_⟩
  intro n
  dsimp [tapeKernel]
  have hh := mul_le_mul_of_nonneg_right (H n).2 (T n).1
  linarith

def tapePartialEnergy (p q : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,(p i-q i)^2

theorem tapeKernel_defect_sandwich {a : ℝ} (ha : a∈Icc 0 1) {p q : ℕ→ℝ}
    (hp : ∀ n,p n∈Icc 0 1) (hq : ∀ n,q n∈Icc 0 1) (n : ℕ) :
    tapeKernel a p q n≤Real.exp (-(a^2/8)*tapePartialEnergy p q n) ∧
    1-tapeKernel a p q n≤a^2*tapePartialEnergy p q n := by
  have T := (tapeKernel_defect_monotone ha hp hq).1
  induction n with
  | zero => simp [tapeKernel,tapePartialEnergy]
  | succ n hn =>
    obtain ⟨⟨hb0,hb1⟩,hlo,hhi⟩ := coordinateDot_bounds ha (hp n) (hq n)
    have e : -(a^2/8)*tapePartialEnergy p q (n+1)=
        -(a^2/8)*(p n-q n)^2+(-(a^2/8)*tapePartialEnergy p q n) := by
      unfold tapePartialEnergy
      rw [Finset.sum_range_succ]
      ring
    constructor
    · have hb : coordinateDot a (p n) (q n) ≤ Real.exp (-(a^2/8)*(p n-q n)^2) := by
        apply le_trans _ (Real.add_one_le_exp _)
        linarith
      rw [tapeKernel,e,Real.exp_add]
      exact mul_le_mul hb hn.1 (T n).1 (Real.exp_nonneg _)
    · have H : (1-coordinateDot a (p n) (q n))*tapeKernel a p q n≤
          1-coordinateDot a (p n) (q n) := by
        simpa using mul_le_mul_of_nonneg_left (T n).2 (sub_nonneg.mpr hb1)
      simp only [tapeKernel,tapePartialEnergy,Finset.sum_range_succ,mul_add]
      exact (show 1-coordinateDot a (p n) (q n)*tapeKernel a p q n≤
        (1-tapeKernel a p q n)+(1-coordinateDot a (p n) (q n)) by linarith).trans
        (add_le_add hn.2 hhi)


variable {W : Type*} [MeasurableSpace W]

/-- Scalar gap on the original probability space, as in the printed hypothesis. -/
def ScalarSpectralGap (μ : Measure W) (S : Finset (W→W)) (K : ℝ) : Prop :=
  ∀ h : W→ℝ,MemLp h 2 μ→
    (∫ w,(h w-∫ z,h z ∂μ)^2 ∂μ)≤
      K*∑ s∈S,∫ w,(h (s w)-h w)^2 ∂μ

def SymmetricMapSet (S : Finset (W→W)) : Prop :=
  ∀ s ∈ S,∃ t∈S,Function.LeftInverse t s ∧ Function.RightInverse t s

theorem bounded_real_integrable {μ : Measure W} [IsFiniteMeasure μ]
    {f : W→ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x,‖f x‖≤C) :
    Integrable f μ :=
  (MemLp.of_bound (p:=1) hf.aestronglyMeasurable C (ae_of_all _ hC)).integrable (by norm_num)

theorem bounded_square_integrable {μ : Measure W} [IsFiniteMeasure μ]
    {f : W→ℝ} (hf : Measurable f) {C : ℝ} (_hC : 0≤C) (hb : ∀ x,|f x|≤C) :
    Integrable (fun x=>f x^2) μ := by
  apply bounded_real_integrable (hf.pow_const 2) (C^2)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

theorem difference_sq_integrable {μ : Measure W} [IsFiniteMeasure μ]
    {f g : W→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x,f x∈Icc 0 1) (hG : ∀ x,g x∈Icc 0 1) :
    Integrable (fun x=>(f x-g x)^2) μ := by
  apply bounded_square_integrable (hf.sub hg) (C:=1) zero_le_one
  intro x
  change |f x-g x|≤1
  exact abs_le.mpr ⟨by linarith [(hF x).1,(hG x).2],by linarith [(hF x).2,(hG x).1]⟩

theorem paired_energy_scalar {μ : Measure W} [IsProbabilityMeasure μ]
    {S : Finset (W→W)} {K : ℝ} (hgap : ScalarSpectralGap μ S K)
    {f : W→ℝ} (hf : Measurable f)
    (hF : ∀ w,f w∈Icc 0 1) :
    (∫ z,(f z.1-f z.2)^2 ∂μ.prod μ)≤
      4*K*∑ s∈S,∫ w,(f (s w)-f w)^2 ∂μ := by
  let m := ∫ w,f w ∂μ
  let g : W→ℝ := fun w=>(f w-m)^2
  have hg : Measurable g := (hf.sub measurable_const).pow_const 2
  have gI : Integrable g μ := bounded_square_integrable (hf.sub measurable_const)
    (show 0≤1+|m| by positivity) (fun w=>by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hF w).1]
      linarith [(hF w).2])
  have fI : Integrable (fun z : W×W=>(f z.1-f z.2)^2) (μ.prod μ) :=
    difference_sq_integrable (hf.comp measurable_fst) (hf.comp measurable_snd)
      (fun z=>hF z.1) (fun z=>hF z.2)
  have h1 : (∫ z : W×W,g z.1 ∂μ.prod μ)=(∫ w,g w ∂μ) := by
    have e := integral_map (μ:=μ.prod μ) measurable_fst.aemeasurable hg.aestronglyMeasurable
    rw [(measurePreserving_fst (μ:=μ) (ν:=μ)).map_eq] at e
    exact e.symm
  have h2 : (∫ z : W×W,g z.2 ∂μ.prod μ)=(∫ w,g w ∂μ) := by
    have e := integral_map (μ:=μ.prod μ) measurable_snd.aemeasurable hg.aestronglyMeasurable
    rw [(measurePreserving_snd (μ:=μ) (ν:=μ)).map_eq] at e
    exact e.symm
  have e : (∫ z : W×W, (2:ℝ)*g z.1+2*g z.2 ∂μ.prod μ)=4*(∫ w,g w ∂μ) := by
    rw [integral_add ((gI.comp_fst μ).const_mul _) ((gI.comp_snd μ).const_mul _),
      integral_const_mul,integral_const_mul,h1,h2]
    ring
  have hle : (∫ z,(f z.1-f z.2)^2 ∂μ.prod μ)≤4*(∫ w,g w ∂μ) := by
    rw [←e]
    apply integral_mono fI (((gI.comp_fst μ).const_mul _).add ((gI.comp_snd μ).const_mul _))
    intro z
    dsimp [g]
    nlinarith [sq_nonneg ((f z.1-m)+(f z.2-m))]
  have hf2 : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (fun w=>by
      simpa [Real.norm_eq_abs,abs_of_nonneg (hF w).1] using (hF w).2))
  have hvar := hgap f hf2
  change (∫ w,g w ∂μ)≤K*∑ s∈S,∫ w,(f (s w)-f w)^2 ∂μ at hvar
  calc
    _ ≤ 4*(∫ w,g w ∂μ) := hle
    _ ≤ 4*(K*∑ s∈S,∫ w,(f (s w)-f w)^2 ∂μ) :=
      mul_le_mul_of_nonneg_left hvar (by norm_num)
    _ = _ := by ring

theorem kernel_measurable {V : Type*} [MeasurableSpace V] (a : ℝ) {p q : ℕ→V→ℝ}
    (hp : ∀ n,Measurable (p n)) (hq : ∀ n,Measurable (q n)) (n : ℕ) :
    Measurable (fun x=>tapeKernel a (fun k=>p k x) (fun k=>q k x) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n hn =>
    change Measurable (fun x=>coordinateDot a (p n x) (q n x)*
      tapeKernel a (fun k=>p k x) (fun k=>q k x) n)
    have h := hp n
    have j := hq n
    apply Measurable.mul _ hn
    simp only [coordinateDot_formula,coordinateDenom]
    fun_prop

theorem tapeDefect_integrable {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsFiniteMeasure μ]
    {a : ℝ} (ha : a∈Icc 0 1) {p q : ℕ→V→ℝ} (hp : ∀ n,Measurable (p n))
    (hq : ∀ n,Measurable (q n)) (hP : ∀ n x,p n x∈Icc 0 1) (hQ : ∀ n x,q n x∈Icc 0 1)
    (n : ℕ) : Integrable (fun x=>1-tapeKernel a (fun k=>p k x) (fun k=>q k x) n) μ := by
  apply bounded_real_integrable (measurable_const.sub (kernel_measurable a hp hq n)) 1
  intro x
  have h := (tapeKernel_defect_monotone ha (fun i=>hP i x) (fun i=>hQ i x)).1 n
  change ‖1-tapeKernel a (fun i=>p i x) (fun i=>q i x) n‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
  linarith [h.1]


theorem paired_energy_tape {μ : Measure W} [IsProbabilityMeasure μ]
    {S : Finset (W→W)} {K : ℝ} (hgap : ScalarSpectralGap μ S K)
    (hs : ∀ s∈S,Measurable s) {a : ℝ} (ha : a∈Icc 0 1)
    {p : ℕ→W→ℝ} (hp : ∀ n,Measurable (p n)) (hP : ∀ n w,p n w∈Icc 0 1) (n : ℕ) :
    (∫ z : W×W,1-tapeKernel a (fun i=>p i z.1) (fun i=>p i z.2) n ∂μ.prod μ)≤
      4*K*∑ s∈S,∫ w,1-tapeKernel a (fun i=>p i (s w)) (fun i=>p i w) n ∂μ := by
  let f (i : FeatureIndex n) (w : W) := tapeFeature a (fun k=>p k w) n i
  have hf (i : FeatureIndex n) : Measurable (f i) := tapeFeature_measurable a hp n i
  have hF (i : FeatureIndex n) (w : W) : f i w ∈ Icc 0 1 :=
    tapeFeature_bounds ha.1 (fun k=>(hP k w).1) n i
  have hPair (i : FeatureIndex n) : Integrable
      (fun z : W×W =>(f i z.1-f i z.2)^2) (μ.prod μ) :=
    difference_sq_integrable ((hf i).comp measurable_fst) ((hf i).comp measurable_snd)
      (fun z=>hF i z.1) (fun z=>hF i z.2)
  have hEdge (s : W→W) (h : s∈S) (i : FeatureIndex n) :
      Integrable (fun w=>(f i (s w)-f i w)^2) μ :=
    difference_sq_integrable ((hf i).comp (hs s h)) (hf i) (fun w=>hF i (s w)) (hF i)
  have L := integral_finsetSum (μ:=μ.prod μ) Finset.univ (fun i _=>hPair i)
  simp_rw [show ∀ z : W×W,(∑ i : FeatureIndex n,(f i z.1-f i z.2)^2)=
    2*(1-tapeKernel a (fun i=>p i z.1) (fun i=>p i z.2) n)
    from fun z=>tapeFeature_squared_distance a _ _ n,integral_const_mul] at L
  have E (s : W→W) (h : s∈S) := integral_finsetSum (μ:=μ) Finset.univ (fun i _=>hEdge s h i)
  have E' (s : W→W) (h : s∈S) : (∑ i : FeatureIndex n,∫ w,(f i (s w)-f i w)^2 ∂μ)=
      2*(∫ w,1-tapeKernel a (fun i=>p i (s w)) (fun i=>p i w) n ∂μ) := by
    rw [←E s h]
    simp_rw [show ∀ w,(∑ i : FeatureIndex n,(f i (s w)-f i w)^2)=
      2*(1-tapeKernel a (fun i=>p i (s w)) (fun i=>p i w) n)
      from fun w=>tapeFeature_squared_distance a _ _ n]
    rw [integral_const_mul]
  have hSum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i (_ : i∈Finset.univ)=>paired_energy_scalar hgap (hf i) (hF i))
  rw [←L,←Finset.mul_sum,Finset.sum_comm] at hSum
  have e : (∑ s∈S, ∑ i : FeatureIndex n,∫ w,(f i (s w)-f i w)^2 ∂μ)=
      2*(∑ s∈S,∫ w,1-tapeKernel a (fun i=>p i (s w)) (fun i=>p i w) n ∂μ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl E'
  rw [e] at hSum
  linarith

def fullTapeEnergy (p q : ℕ→ℝ) : ℝ≥0∞ :=
  ∑' i,ENNReal.ofReal ((p i-q i)^2)

def fullTapeDefect (a : ℝ) (p q : ℕ→ℝ) : ℝ≥0∞ :=
  ⨆ n,ENNReal.ofReal (1-tapeKernel a p q n)

theorem fullTapeEnergy_iSup (p q : ℕ→ℝ) :
    fullTapeEnergy p q=⨆ n,ENNReal.ofReal (tapePartialEnergy p q n) := by
  simp_rw [fullTapeEnergy,ENNReal.tsum_eq_iSup_nat,tapePartialEnergy,
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]

theorem fullTapeEnergy_measurable {V : Type*} [MeasurableSpace V] {p q : ℕ→V→ℝ}
    (hp : ∀ n,Measurable (p n)) (hq : ∀ n,Measurable (q n)) :
    Measurable (fun x=>fullTapeEnergy (fun k=>p k x) (fun k=>q k x)) := by
  apply Measurable.tsum
  intro i
  exact ((hp i).sub (hq i)).pow_const 2 |>.ennreal_ofReal

theorem fullTapeDefect_measurable {V : Type*} [MeasurableSpace V] (a : ℝ) {p q : ℕ→V→ℝ}
    (hp : ∀ n,Measurable (p n)) (hq : ∀ n,Measurable (q n)) :
    Measurable (fun x=>fullTapeDefect a (fun k=>p k x) (fun k=>q k x)) := by
  apply Measurable.iSup
  intro n
  exact (measurable_const.sub (kernel_measurable a hp hq n)).ennreal_ofReal

theorem fullTapeDefect_upper {a : ℝ} (ha : a∈Icc 0 1) {p q : ℕ→ℝ}
    (hp : ∀ n,p n∈Icc 0 1) (hq : ∀ n,q n∈Icc 0 1) :
    fullTapeDefect a p q ≤ min 1 (ENNReal.ofReal (a^2)*fullTapeEnergy p q) := by
  apply iSup_le
  intro n
  apply le_min
  · exact ENNReal.ofReal_le_one.mpr (by linarith [(tapeKernel_defect_monotone ha hp hq).1 n |>.1])
  · refine (ENNReal.ofReal_le_ofReal (tapeKernel_defect_sandwich ha hp hq n).2).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg a)]
    have h : ENNReal.ofReal (tapePartialEnergy p q n) ≤ fullTapeEnergy p q := by
      rw [fullTapeEnergy_iSup]
      exact le_iSup (fun j=>ENNReal.ofReal (tapePartialEnergy p q j)) n
    gcongr

theorem fullTapeDefect_eq_one_of_energy_top {a : ℝ} (ha : a∈Ioc 0 1) {p q : ℕ→ℝ}
    (hp : ∀ n,p n∈Icc 0 1) (hq : ∀ n,q n∈Icc 0 1)
    (hInf : fullTapeEnergy p q=∞) : fullTapeDefect a p q=1 := by
  have ha' : a∈Icc 0 1 := ⟨ha.1.le,ha.2⟩
  apply le_antisymm ((fullTapeDefect_upper ha' hp hq).trans (min_le_left _ _))
  have hMon : Monotone (fun n=>ENNReal.ofReal (tapePartialEnergy p q n)) := by
    apply monotone_nat_of_le_succ
    intro n
    apply ENNReal.ofReal_le_ofReal
    unfold tapePartialEnergy
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (p n-q n)]
  have hL := tendsto_atTop_iSup hMon
  rw [←fullTapeEnergy_iSup,hInf] at hL
  have hT := ENNReal.tendsto_ofReal_nhds_top.mp hL
  have hT' : Tendsto (fun n=>-(a^2/8)*tapePartialEnergy p q n) atTop atBot := by
    have hap : 0<a := ha.1
    have h := Tendsto.const_mul_atTop (show 0<a^2/8 by positivity) hT
    have he := Filter.tendsto_neg_atTop_atBot.comp h
    convert he using 1
    ext n
    simp
  have hLim : Tendsto (fun n=>ENNReal.ofReal (1-Real.exp (-(a^2/8)*tapePartialEnergy p q n)))
      atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_atBot.comp hT')
    simpa using ENNReal.tendsto_ofReal hh
  apply le_of_tendsto_of_tendsto' hLim tendsto_const_nhds
  intro n
  apply le_trans _ (le_iSup (fun k=>ENNReal.ofReal (1-tapeKernel a p q k)) n)
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (tapeKernel_defect_sandwich ha' hp hq n).1 _)


def pairTapeEnergy (p : ℕ→W→ℝ) (z : W×W) : ℝ≥0∞ :=
  fullTapeEnergy (fun k=>p k z.1) (fun k=>p k z.2)

def edgeTapeEnergy (p : ℕ→W→ℝ) (s : W→W) (w : W) : ℝ≥0∞ :=
  fullTapeEnergy (fun k=>p k (s w)) (fun k=>p k w)

def edgeTapeCap (a : ℝ) (p : ℕ→W→ℝ) (s : W→W) (w : W) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (a^2)*edgeTapeEnergy p s w)

theorem bad_pair_measure_bound {μ : Measure W} [IsProbabilityMeasure μ]
    {S : Finset (W→W)} {K : ℝ} (hK : 0≤K) (hgap : ScalarSpectralGap μ S K)
    (hs : ∀ s∈S,Measurable s) {a : ℝ} (ha : a∈Ioc 0 1)
    {p : ℕ→W→ℝ} (hp : ∀ n,Measurable (p n)) (hP : ∀ n w,p n w∈Icc 0 1) :
    μ.prod μ {z | pairTapeEnergy p z=∞} ≤
      ENNReal.ofReal (4*K)*∑ s∈S,∫⁻ w,edgeTapeCap a p s w ∂μ := by
  have ha' : a∈Icc 0 1 := ⟨ha.1.le,ha.2⟩
  let U (n : ℕ) (z : W×W) := 1-tapeKernel a (fun i=>p i z.1) (fun i=>p i z.2) n
  let V (n : ℕ) (s : W→W) (w : W) := 1-tapeKernel a (fun i=>p i (s w)) (fun i=>p i w) n
  let bad : Set (W×W) := {z | pairTapeEnergy p z=∞}
  have mBad : MeasurableSet bad := (fullTapeEnergy_measurable
    (fun n=>(hp n).comp measurable_fst) (fun n=>(hp n).comp measurable_snd)) (measurableSet_singleton ∞)
  have hUI (n : ℕ) : Integrable (U n) (μ.prod μ) :=
    tapeDefect_integrable ha' (fun i=>(hp i).comp measurable_fst) (fun i=>(hp i).comp measurable_snd)
      (fun i z=>hP i z.1) (fun i z=>hP i z.2) n
  have hVI (n : ℕ) (s : W→W) (h : s∈S) : Integrable (V n s) μ :=
    tapeDefect_integrable ha' (fun i=>(hp i).comp (hs s h)) hp
      (fun i w=>hP i (s w)) hP n
  have hUnonneg (n : ℕ) (z : W×W) : 0≤U n z :=
    sub_nonneg.mpr ((tapeKernel_defect_monotone ha' (fun i=>hP i z.1) (fun i=>hP i z.2)).1 n).2
  have hVnonneg (n : ℕ) (s : W→W) (w : W) : 0≤V n s w :=
    sub_nonneg.mpr ((tapeKernel_defect_monotone ha' (fun i=>hP i (s w)) (fun i=>hP i w)).1 n).2
  have hFin (n : ℕ) : (∫⁻ z,ENNReal.ofReal (U n z) ∂μ.prod μ) ≤
      ENNReal.ofReal (4*K)*∑ s∈S,∫⁻ w,edgeTapeCap a p s w ∂μ := by
    have h := ENNReal.ofReal_le_ofReal (paired_energy_tape hgap hs ha' hp hP n)
    change ENNReal.ofReal (∫ z,U n z ∂μ.prod μ)≤
      ENNReal.ofReal ((4*K)*∑ s∈S,∫ w,V n s w ∂μ) at h
    rw [ofReal_integral_eq_lintegral_ofReal (hUI n) (ae_of_all _ (hUnonneg n)),
      ENNReal.ofReal_mul (by positivity : 0≤4*K),
      ENNReal.ofReal_sum_of_nonneg (fun s _=>integral_nonneg (hVnonneg n s))] at h
    refine h.trans ?_
    gcongr with s hmem
    rw [ofReal_integral_eq_lintegral_ofReal (hVI n s hmem) (ae_of_all _ (hVnonneg n s))]
    apply lintegral_mono
    intro w
    exact (le_iSup (fun j=>ENNReal.ofReal (V j s w)) n).trans
      (fullTapeDefect_upper ha' (fun i=>hP i (s w)) (fun i=>hP i w))
  have hMono : Monotone (fun n z=>ENNReal.ofReal (U n z)) := by
    intro m n hmn z
    exact ENNReal.ofReal_le_ofReal ((tapeKernel_defect_monotone ha'
      (fun i=>hP i z.1) (fun i=>hP i z.2)).2 hmn)
  have hMeas (n : ℕ) : Measurable (fun z=>ENNReal.ofReal (U n z)) :=
    (measurable_const.sub (kernel_measurable a (fun i=>(hp i).comp measurable_fst)
      (fun i=>(hp i).comp measurable_snd) n)).ennreal_ofReal
  have hInd : (fun z=>bad.indicator (fun _=> (1:ℝ≥0∞)) z)≤(fun z=>⨆ n,ENNReal.ofReal (U n z)) := by
    intro z
    change bad.indicator (fun _=>(1:ℝ≥0∞)) z≤⨆ n,ENNReal.ofReal (U n z)
    by_cases hz : z∈bad
    · rw [indicator_of_mem hz]
      exact (fullTapeDefect_eq_one_of_energy_top ha (fun i=>hP i z.1) (fun i=>hP i z.2) hz).ge
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hle := lintegral_mono (μ:=μ.prod μ) hInd
  change (∫⁻ z,bad.indicator (fun _=> (1:ℝ≥0∞)) z ∂μ.prod μ)≤
    (∫⁻ z,⨆ n,ENNReal.ofReal (U n z) ∂μ.prod μ) at hle
  rw [lintegral_indicator mBad,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,lintegral_iSup hMeas hMono] at hle
  exact hle.trans (iSup_le hFin)

/-- The exact straightening lemma: finite symmetric probability-preserving generators,
ordinary scalar spectral gap, and almost-sure edgewise finite squared variation. -/
theorem printed_straightening_10_A_2 (μ : Measure W) [IsProbabilityMeasure μ]
    (S : Finset (W→W)) (_hSymm : SymmetricMapSet S)
    (hs : ∀ s∈S,MeasurePreserving s μ μ)
    (hgap : ∃ K : ℝ,ScalarSpectralGap μ S K)
    (p : ℕ→W→ℝ) (hp : ∀ n,Measurable (p n)) (hP : ∀ n w,p n w∈Icc 0 1)
    (hEdge : ∀ s∈S,∀ᵐ w ∂μ,edgeTapeEnergy p s w<∞) :
    ∃ t : ℕ→ℝ,(∀ n,t n∈Icc 0 1) ∧
      ∀ᵐ w ∂μ,fullTapeEnergy (fun i=>p i w) t<∞ := by
  obtain ⟨K,hK⟩ := hgap
  let M := max K 0
  have hM : 0≤M := le_max_right _ _
  have hgapM : ScalarSpectralGap μ S M := by
    intro f hf
    refine (hK f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Finset.sum_nonneg (fun s _=>integral_nonneg (fun _=>sq_nonneg _))
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hA (n : ℕ) : a n∈Ioc 0 1 := by
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    exact ⟨by dsimp [a]; positivity,(div_le_one (by linarith : (0:ℝ)<n+1)).2 (by linarith)⟩
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let bad : Set (W×W) := {z | pairTapeEnergy p z=∞}
  have limEdge (s : W→W) (hS : s∈S) :
      Tendsto (fun n=>∫⁻ w,edgeTapeCap (a n) p s w ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence
      (μ:=μ) (F:=fun n w=>edgeTapeCap (a n) p s w) (f:=fun _=>0) (fun _=>1)
      (fun n=>measurable_const.min (measurable_const.mul
        (fullTapeEnergy_measurable (fun i=>(hp i).comp (hs s hS).measurable) hp)))
      (fun n=>ae_of_all _ (fun w=>min_le_left _ _)) (by simp)
    rw [lintegral_zero] at h
    apply h
    filter_upwards [hEdge s hS] with w hw
    have h0 : Tendsto (fun n=>ENNReal.ofReal ((a n)^2)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (ha.pow 2)
    have h1 := ENNReal.Tendsto.mul_const h0 (b:=edgeTapeEnergy p s w) (Or.inr hw.ne)
    have h2 := (tendsto_const_nhds (x:=(1:ℝ≥0∞))).min h1
    simpa [edgeTapeCap] using h2
  have htSum := tendsto_finsetSum S limEdge
  simp only [Finset.sum_const_zero] at htSum
  have ht := ENNReal.Tendsto.const_mul htSum (a:=ENNReal.ofReal (4*M)) (Or.inr ENNReal.ofReal_ne_top)
  have hBound (n : ℕ) : μ.prod μ bad ≤
      ENNReal.ofReal (4*M)*∑ s∈S,∫⁻ w,edgeTapeCap (a n) p s w ∂μ :=
    bad_pair_measure_bound hM hgapM (fun s hS=>(hs s hS).measurable) (hA n) hp hP
  have h0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hBound
  rw [mul_zero] at h0
  have hBadZero : μ.prod μ bad=0 := le_antisymm h0 zero_le
  have hPair : ∀ᵐ z ∂μ.prod μ,pairTapeEnergy p z<∞ := by
    rw [ae_iff]
    simpa only [bad,lt_top_iff_ne_top,not_not] using hBadZero
  obtain ⟨v,hv⟩ := (Measure.ae_ae_of_ae_prod hPair).exists
  refine ⟨fun i=>p i v,fun i=>hP i v,?_⟩
  filter_upwards [hv] with w hw
  change fullTapeEnergy (fun i=>p i v) (fun i=>p i w)<∞ at hw
  unfold fullTapeEnergy at hw ⊢
  simpa only [show ∀ i,(p i w-p i v)^2=(p i v-p i w)^2 from fun i=>by ring] using hw

end InvariantsUniversality.InvariantChoice.SpectralStraightening
end
#print axioms InvariantsUniversality.InvariantChoice.SpectralStraightening.coordinateDot_bounds

#print axioms InvariantsUniversality.InvariantChoice.SpectralStraightening.printed_straightening_10_A_2
