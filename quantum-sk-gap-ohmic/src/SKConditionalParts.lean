module
public import SKOnePower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {z : PowerDraw n}

def cavityPairing (β : ℝ) (p : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ)
    (ν : Measure (History n)) :=
  ∫ x, T x * ((∑ j, staticCoord β (x e,x j)^p) -
    m * ∫ y, staticCoord β (x e,y)^p ∂ν) ∂iidPaths ν m

def cavityScore (β : ℝ) (k : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ)
    (g : TensorSample n (k+1)) (ν : Measure (History n)) :=
  ∫ x, T x * tensorSource β g (x e) ∂iidPaths ν m

theorem conditional_power_parts (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n)
    (r : Summable (fun j => randomBill j z)) (k : ℕ) (t : ℝ)
    (e : Fin m) {T : (Fin m → History n) → ℝ} (w : Tame T) :
    let B := fun g => commonBath Γ β γ X (Function.update a k t) J (refreshPower k (z,g))
    (∫ g, cavityScore β k e T g (B g) ∂tensorLaw n (k+1)) =
      powerScale n k γ * t * ∫ g, cavityPairing β (k+1) e T (B g) ∂tensorLaw n (k+1) := by
  intro B
  have := cavity_prob hg hb X J
  let F := powerFeature (n:=n) (k:=k+1) β
  have d (p q : History n) : rowDot F p q = staticCoord β (p,q)^(k+1) :=
    scalar_tensor (k+1) β (p,q)
  have u (g : TensorSample n (k+1)) (p : History n) :
      (∑ i, g i * F i p) = tensorSource β g p :=
    by unfold tensorSource tensorForm F powerFeature; exact sum_congr rfl fun i _ => mul_comm _ _
  have l (g : TensorSample n (k+1)) :
      lineLaw (cavityBath Γ β X J) (erasePower β γ a z k) F (powerScale n k γ*t) g = B g := by
    unfold B commonBath
    rw [refresh_score hn β γ ha r]
    rfl
  have j := replica_parts (μ:=cavityBath Γ β X J) (F:=F)
    (erase_tame hn β γ ha r k) (feature_tame β) (powerScale n k γ*t) e w
  have eq1 (g : TensorSample n (k+1)) (ν : Measure (History n)) :
      fieldTest F e T g ν = cavityScore β k e T g ν := by
    simp only [fieldTest,cavityScore,u]
  have eq2 (ν : Measure (History n)) : dotTest F e T ν = cavityPairing β (k+1) e T ν := by
    simp only [dotTest,cavityPairing,d]
  simp only [eq1,eq2,l] at j
  exact j

-- REPORTS
end SK
end
end
#check SK.conditional_power_parts
#print axioms SK.conditional_power_parts
