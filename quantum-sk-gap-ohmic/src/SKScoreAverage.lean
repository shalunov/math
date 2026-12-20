module
public import SKCenteredScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def meanBill (n : ℕ) (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (k : ℕ) (d x : ℝ) :=
  bendGap (variedMean n Γ β γ X a k) d x + 2 + 2*(β^2+5)*Real.sqrt n

theorem expected_envelope (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (u : x+d ∈ Set.Icc (1:ℝ) 2) (v : x-d ∈ Set.Icc (1:ℝ) 2) :
    let M := variedMean n Γ β γ X a k
    let Y := fun (z : Combined n) y => variedLog Γ β γ X a k y z
    let C := fun z => scoreEnvelope M d x (Y z)
    Integrable C (combinedLaw n) ∧
      (∫ z, C z ∂combinedLaw n) ≤ meanBill n Γ β γ X a k d x := by
  intro M Y C
  let V := fun t z => |Y z t - M t|
  have i {t} (r : t ∈ Set.Icc (1:ℝ) 2) : Integrable (V t) (combinedLaw n) :=
    ((varied_int hg hb hn h ha X k r).sub (integrable_const _)).abs
  have c {t} (r : t ∈ Set.Icc (1:ℝ) 2) : (∫ z, V t z ∂combinedLaw n) ≤ (β^2+5)*Real.sqrt n/2 :=
    (ass_fluctuation hg hb hn h (vary_box ha k r) X).2
  let W := bendGap M d x + 2
  have a1 : Integrable (fun z => W + V (x+d) z) (combinedLaw n) := (integrable_const W).add (i u)
  have a2 : Integrable (fun z => W + V (x+d) z + V (x-d) z) (combinedLaw n) := a1.add (i v)
  refine ⟨a2.add ((i p).const_mul _),?_⟩
  change (∫ z, W + V (x+d) z + V (x-d) z + 2 * V x z ∂combinedLaw n) ≤ W + 2*(β^2+5)*Real.sqrt n
  rw [integral_add a2 ((i p).const_mul _),integral_add a1 (i v),
    integral_add (integrable_const _) (i u),integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith [c p,c u,c v]

theorem mean_bill_area (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ) (p : 0 < d) (q : d ≤ 1/2) :
    IntervalIntegrable (meanBill n Γ β γ X a k d) volume (1+d) (2-d) ∧
    (∫ t in 1+d..2-d, meanBill n Γ β γ X a k d t) ≤
      8*powerScale n k γ ^ 2 * d^2 + 2 + 2*(β^2+5)*Real.sqrt n := by
  let M := variedMean n Γ β γ X a k
  obtain ⟨j,w⟩ := second_area (M:=M) (L:=4*powerScale n k γ ^ 2) (by positivity)
    (fun _ i _ l => varied_lipschitz hg hb hn h ha X k i l) p q
  let A := 2*(β^2+5)*Real.sqrt n
  have l : IntervalIntegrable (fun t => bendGap M d t + 2) volume (1+d) (2-d) :=
    j.add intervalIntegrable_const
  refine ⟨l.add intervalIntegrable_const,?_⟩
  unfold meanBill bendGap
  erw [intervalIntegral.integral_add l intervalIntegrable_const,
    intervalIntegral.integral_add j intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  change _ ≤ _ + A
  unfold M at w
  unfold A
  linarith [show 0 ≤ d*(2*(β^2+5)*Real.sqrt n) by positivity]

-- REPORTS
end SK
end
end
#check SK.expected_envelope
#print axioms SK.expected_envelope
#check SK.mean_bill_area
#print axioms SK.mean_bill_area
