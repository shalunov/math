module
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SKJointKMS

/-- The physical finite-temperature kernel on a nonnegative frequency. -/
def fold (β t ω : ℝ) : ℝ :=
  (Real.exp (-t*ω)+Real.exp (-(β-t)*ω))/(1+Real.exp (-β*ω))

/-- The two oriented Boltzmann factors before dividing by the partition. -/
def heat (β t x y : ℝ) : ℝ := Real.exp (-((β-t)*x+t*y))

/-- Symmetric Boltzmann weight. Ordered pairs retain their original total
mass; in particular the (x=y) coefficient is not doubled or removed. -/
def edge (β x y : ℝ) : ℝ := (Real.exp (-β*x)+Real.exp (-β*y))/2

theorem edge_nonneg (β x y : ℝ) : 0≤edge β x y := by unfold edge; positivity

theorem fold_at_zero (β t : ℝ) : fold β t 0=1 := by
  norm_num [fold]

theorem fold_nonneg (β t ω : ℝ) : 0≤fold β t ω := by unfold fold; positivity

theorem fold_le_one {β t ω : ℝ} (ht : 0≤t) (hb : t≤β) (hw : 0≤ω) :
    fold β t ω≤1 := by
  let a := Real.exp (-t*ω)
  let b := Real.exp (-(β-t)*ω)
  have ha : a≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb' : b≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hw])
  have he : a*b=Real.exp (-β*ω) := by
    dsimp [a,b]
    rw [← Real.exp_add]
    congr 1
    ring
  unfold fold
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (-β*ω))).mpr
  rw [one_mul,← he]
  change a+b≤1+a*b
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb')]

/-- Exact reverse-transition pairing at fixed parameter β (before any
limit). This is valid even when the levels coincide. -/
theorem reverse_pair_fold (β t x y : ℝ) :
    (heat β t x y+heat β t y x)/2 = edge β x y*fold β t |y-x| := by
  have pair (a b : ℝ) :
      (heat β t a b+heat β t b a)/2 = edge β a b*fold β t (b-a) := by
    have hx : heat β t a b = Real.exp (-β*a)*Real.exp (-t*(b-a)) := by
      unfold heat
      rw [← Real.exp_add]
      congr 1
      ring
    have hy : heat β t b a = Real.exp (-β*a)*Real.exp (-(β-t)*(b-a)) := by
      unfold heat
      rw [← Real.exp_add]
      congr 1
      ring
    have hz : Real.exp (-β*b) = Real.exp (-β*a)*Real.exp (-β*(b-a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hx,hy,edge,fold,hz]
    have hp : 0 < 1+Real.exp (-β*(b-a)) := by positivity
    field_simp [hp.ne']
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact pair x y
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),add_comm (heat β t x y)]
    rw [show edge β x y=edge β y x by simp [edge,add_comm]]
    exact pair y x

/-- `Raw` uses both orientations in the original Gibbs trace. `Gram` can
be a square (a scalar test of the joint matrix) or a signed mixed entry. -/
def raw {I : Type*} (β t : ℝ) (E : I→ℝ) (Gram : I→I→ℝ) (j : I×I) :=
  heat β t (E j.1) (E j.2)*Gram j.1 j.2

def edgeMass {I : Type*} (β : ℝ) (E : I→ℝ) (Gram : I→I→ℝ) (j : I×I) :=
  edge β (E j.1) (E j.2)*Gram j.1 j.2

def frequency {I : Type*} (E : I→ℝ) (j : I×I) := |E j.2-E j.1|

theorem raw_abs_control {I : Type*} {β t : ℝ} (ht : 0≤t) (hb : t≤β)
    (E : I→ℝ) (Gram : I→I→ℝ) (j : I×I) :
    |raw β t E Gram j|≤ 2*(edge β (E j.1) (E j.2)*|Gram j.1 j.2|) := by
  have hp := reverse_pair_fold β t (E j.1) (E j.2)
  have hle := mul_le_mul_of_nonneg_left
    (fold_le_one ht hb (abs_nonneg (E j.2-E j.1))) (edge_nonneg β (E j.1) (E j.2))
  rw [mul_one,← hp] at hle
  have h₁ : 0≤heat β t (E j.1) (E j.2) := Real.exp_nonneg _
  have h₂ : 0≤heat β t (E j.2) (E j.1) := Real.exp_nonneg _
  have hx : heat β t (E j.1) (E j.2)≤2*edge β (E j.1) (E j.2) := by linarith
  rw [raw,abs_mul,abs_of_nonneg h₁,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem raw_summable {I : Type*} {β t : ℝ} (ht : 0≤t) (hb : t≤β)
    (E : I→ℝ) (Gram : I→I→ℝ)
    (h : Summable fun j : I×I => edge β (E j.1) (E j.2)*|Gram j.1 j.2|) :
    Summable (raw β t E Gram) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun j=>by simpa only [Real.norm_eq_abs] using raw_abs_control ht hb E Gram j)
    (h.mul_left 2)

/-- Absolutely summable countable reverse-pairing: no finite matrix
truncation is substituted for the actual countable Gibbs trace. -/
theorem raw_tsum_fold {I : Type*} {β t : ℝ} (ht : 0≤t) (hb : t≤β)
    (E : I→ℝ) (Gram : I→I→ℝ) (hSym : ∀ a b, Gram a b=Gram b a)
    (h : Summable fun j : I×I => edge β (E j.1) (E j.2)*|Gram j.1 j.2|) :
    (∑' j, raw β t E Gram j) =
      ∑' j : I×I, edgeMass β E Gram j*fold β t (frequency E j) := by
  let rawF := raw β t E Gram
  let revF := fun j : I×I => rawF (j.2,j.1)
  have hr : Summable rawF := raw_summable ht hb E Gram h
  have hrev : Summable revF := (Equiv.prodComm I I).summable_iff.mpr hr
  have hes : (∑' j, revF j)=(∑' j, rawF j) :=
    (Equiv.prodComm I I).tsum_eq rawF
  have point (j : I×I) :
      (rawF j+revF j)/2=edgeMass β E Gram j*fold β t (frequency E j) := by
    dsimp [rawF,revF,raw,edgeMass,frequency]
    rw [← hSym j.1 j.2,← add_mul]
    calc
      _ = ((heat β t (E j.1) (E j.2)+heat β t (E j.2) (E j.1))/2)*Gram j.1 j.2 := by ring
      _ = _ := by rw [reverse_pair_fold]; ring
  simp_rw [← point]
  change (∑' j, rawF j) = _
  rw [tsum_div_const,hr.tsum_add hrev,hes]
  ring

end SKJointKMS
end
end

#print axioms SKJointKMS.reverse_pair_fold
#print axioms SKJointKMS.raw_summable
#print axioms SKJointKMS.raw_tsum_fold
