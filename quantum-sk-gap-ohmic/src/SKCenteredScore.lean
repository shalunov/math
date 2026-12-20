module
public import SKCurvatureArea

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def bendGap (M : ℝ → ℝ) (d x : ℝ) := (M (x+d)-M x)+(M (x-d)-M x)

def scoreEnvelope (M : ℝ → ℝ) (d x : ℝ) (Y : ℝ → ℝ) :=
  bendGap M d x + 2 + |Y (x+d)-M (x+d)| + |Y (x-d)-M (x-d)| + 2*|Y x-M x|

theorem tilt_envelope {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {f : P → ℝ} (v : Tame f) (M Y : ℝ → ℝ)
    (u : Real.log (expoZ μ f) = Y (x+d) - Y x)
    (b : Real.log (expoZ μ (fun p => -f p)) = Y (x-d) - Y x)
    (q : 0 ≤ bendGap M d x) :
    (∫ p, |f p - (M (x+d)-M x)| ∂μ) ≤ scoreEnvelope M d x Y := by
  have w := two_sided_exp (μ:=μ) v (M (x+d)-M x) (M (x-d)-M x) _ le_rfl
    (by unfold bendGap at q;linarith)
  rw [u,b] at w
  have t (z) : |Y z - Y x - (M z-M x)| ≤ |Y z-M z| + |Y x-M x| := by
    rw [sub_sub_sub_comm]
    exact abs_sub .. 
  unfold scoreEnvelope bendGap
  linarith [t (x+d),t (x-d)]

theorem local_power_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (u : x+d ∈ Set.Icc (1:ℝ) 2) (v : x-d ∈ Set.Icc (1:ℝ) 2)
    (J : Sample n) {z : PowerDraw n} (r : Summable (fun j => randomBill j z)) :
    let M := variedMean n Γ β γ X a k
    let Y := fun y => variedLog Γ β γ X a k y (J,z)
    let B := commonBath Γ β γ X (Function.update a k x) J z
    (∫ p, |d * powerScale n k γ * tensorSource β (z k) p - (M (x+d)-M x)| ∂B) ≤
      scoreEnvelope M d x Y := by
  intro M Y B
  have := cavity_prob hg hb X J
  have : IsProbabilityMeasure B := reweight_prob _ (vary_tame hn β γ ha r k x)
  have b := (power_shift hg hb hn ha γ X J r k x (x+d)).1
  have c := (power_shift hg hb hn ha γ X J r k x (x-d)).1
  rw [add_sub_cancel_left] at b
  simp only [show x-d-x = -d by ring,neg_mul] at c
  exact tilt_envelope (μ:=B) (tame_mul (tame_const _) (source_tame _ _)) M Y b c
    (varied_convex_mid hg hb hn h ha X k p u v)

-- REPORTS
end SK
end
end
#check SK.tilt_envelope
#print axioms SK.tilt_envelope
#check SK.local_power_cost
#print axioms SK.local_power_cost
