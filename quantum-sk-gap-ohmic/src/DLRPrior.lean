module
public import DLRWindow


/-! Poisson -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

/-- The observable path space. No bound on the number of jumps on the line is imposed. -/
def PathP := {y : ℝ → Bool // Measurable y ∧ {t | ¬ ContinuousAt y t}.Countable ∧
    ∀ t, ContinuousWithinAt y (Set.Ici t) t}
instance instPathM : MeasurableSpace PathP := inferInstanceAs (MeasurableSpace
  {y : ℝ → Bool // Measurable y ∧ {t | ¬ ContinuousAt y t}.Countable ∧
    ∀ t, ContinuousWithinAt y (Set.Ici t) t})

def bitP (y : PathP) : ℝ → Bool := y.val
theorem bitMeas (t : ℝ) : Measurable (fun y => bitP y t) :=
  (measurable_pi_apply t).comp (measurable_subtype_coe (p:=fun y : ℝ → Bool =>
    Measurable y ∧ {t | ¬ ContinuousAt y t}.Countable ∧ ∀ t, ContinuousWithinAt y (Set.Ici t) t))

theorem bitPath (y : PathP) : Measurable (bitP y) := y.property.1
theorem bitAE (y : PathP) : ∀ᵐ t ∂volume, ContinuousAt (bitP y) t :=
  ae_iff.mpr (y.property.2.1.measure_zero _)

theorem bitRight (y : PathP) {t : ℝ} {x : ℕ → ℝ}
    (l : Tendsto x atTop (𝓝 t)) (e : ∀ᶠ m in atTop, t ≤ x m) :
    ∀ᶠ m in atTop, bitP y (x m) = bitP y t := by
  have v := (y.property.2.2 t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l,e⟩)
  rw [nhds_discrete,tendsto_pure] at v
  exact v

def nextBit (m : ℕ) (a : Bool) := if Even m then a else !a
def poissonP (u : ℝ) (a b : Bool) :=
  ∑' m : ℕ, if nextBit m a = b then Real.exp (-u)*(u^m/m.factorial) else 0

theorem parityP (m : ℕ) (a b : Bool) :
    (if nextBit m a = b then (1:ℝ) else 0) = (1+(-1:ℝ)^m*sg a*sg b)/2 := by
  rcases Nat.even_or_odd m with h|h
  · rw [h.neg_one_pow]
    cases a <;> cases b <;> norm_num [nextBit,h,sg]
  · rw [h.neg_one_pow]
    cases a <;> cases b <;> norm_num [nextBit,h,sg]

theorem poissonTransition (Γ t : ℝ) (a b : Bool) :
    poissonP (Γ*t) a b = step (rho Γ t) a b := by
  let u := Γ*t
  have e (x : ℝ) : HasSum (fun m : ℕ => x^m/(m.factorial:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have s := ((e u).add (((e (-u)).mul_right (sg a)).mul_right (sg b))).mul_left
    (Real.exp (-u)/2)
  have k : HasSum (fun m : ℕ =>
      if nextBit m a = b then Real.exp (-u)*(u^m/m.factorial) else 0)
      (Real.exp (-u)/2*(Real.exp u+Real.exp (-u)*sg a*sg b)) := by
    apply s.congr_fun
    intro m
    rw [show (-u)^m = (-1:ℝ)^m * u^m by rw [← mul_pow,neg_one_mul]]
    have p := parityP m a b
    rw [show (if nextBit m a = b then Real.exp (-u)*(u^m/m.factorial) else 0) =
      (if nextBit m a = b then (1:ℝ) else 0)*(Real.exp (-u)*(u^m/m.factorial)) by split <;> simp,p]
    ring
  have v : rho Γ t = Real.exp (-u)*Real.exp (-u) := by
    rw [rho,← Real.exp_add]
    unfold u
    congr 1
    ring
  have w : Real.exp (-u)*Real.exp u = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  apply k.tsum_eq.trans
  rw [step,v]
  linear_combination w/2

theorem transitionSum (Γ t : ℝ) (a : Bool) : ∑ b, step (rho Γ t) a b = 1 := by
  simp [step,sg]
  ring

theorem bridgeCompose (Γ s t : ℝ) (a b : Bool) :
    ∑ c, step (rho Γ s) a c * step (rho Γ t) c b = step (rho Γ (s+t)) a b := by
  rw [show rho Γ (s+t) = rho Γ s*rho Γ t by rw [rho,rho,rho,mul_add,Real.exp_add]]
  cases a <;> cases b <;> norm_num [step,sg] <;> ring

end Marked
end
end

/-! Prior -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

def sampleP (x : SiteX n → ℝ) (y : PathP) : Spins n := fun i => bitP y (x i)
def cylP (x : SiteX n → ℝ) (a : Spins n) := {y | sampleP x y = a}

/-- A stationary fair spin and independent rate-Γ Poisson parity increments,
    specified on arbitrary ordered finite pasts. -/
structure RateP (Γ : ℝ) (μ : Measure PathP) : Prop where
  fair : ∀ t b, μ.real {y | bitP y t = b} = 1/2
  inc : ∀ {n : ℕ} (x : SiteX n → ℝ) (a : Spins n) (t : ℝ) (b : Bool),
    StrictMono x → x (Fin.last n) < t →
    μ.real (cylP x a ∩ {y | bitP y t = b}) =
      μ.real (cylP x a)*poissonP (Γ*(t-x (Fin.last n))) (a (Fin.last n)) b

variable {μ : Measure PathP}
theorem sampleMeas (x : SiteX n → ℝ) : Measurable (sampleP x) :=
  measurable_pi_lambda _ (fun i => bitMeas (x i))
theorem cylinderMeas (x : SiteX n → ℝ) (a : Spins n) : MeasurableSet (cylP x a) :=
  measurableSet_eq_fun (sampleMeas x) measurable_const

theorem eventZero (x : SiteX 0 → ℝ) (a : Spins 0) : cylP x a = {y | bitP y (x 0) = a 0} := by
  ext y
  exact ⟨fun h => congrFun (show sampleP x y = a from h) 0,fun h => funext fun i => by
    rw [show i = 0 by omega]; exact h⟩

theorem cylinderStep (x : SiteX (n+1) → ℝ) (a : Spins (n+1)) :
    cylP x a = cylP (fun i : SiteX n => x i.castSucc) (fun i => a i.castSucc) ∩
      {y | bitP y (x (Fin.last (n+1))) = a (Fin.last (n+1))} := by
  ext y
  change sampleP x y = a ↔ _ = _ ∧ _ = _
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h i.castSucc,congrFun h _⟩
  · rintro ⟨u,v⟩
    funext i
    exact Fin.lastCases (motive:=fun j => sampleP x y j = a j) v (fun j => congrFun u j) i

def piecesP (Γ : ℝ) (x : SiteX n → ℝ) (a : Spins n) :=
  ∏ j : Fin n, step (rho Γ (x j.succ-x j.castSucc)) (a j.castSucc) (a j.succ)

theorem priorRestriction (p : RateP Γ μ) (x : SiteX n → ℝ) (o : StrictMono x) (a : Spins n) :
    μ.real (cylP x a) = (1/2)*piecesP Γ x a := by
  induction n with
  | zero => simp [eventZero,p.fair,piecesP]
  | succ n ih =>
    let t : SiteX n → ℝ := fun i => x i.castSucc
    have l : StrictMono t := fun _ _ h => o (Fin.castSucc_lt_castSucc_iff.mpr h)
    have r : t (Fin.last n) < x (Fin.last (n+1)) := o (Fin.castSucc_lt_last _)
    rw [cylinderStep,p.inc t _ _ _ l r,poissonTransition,ih t l,piecesP,piecesP,
      Fin.prod_univ_castSucc,← mul_assoc]
    rfl

theorem priorMesh (p : RateP Γ μ) (u : 0 < δ) (h : regular δ x) (a : Spins n) :
    μ.real (cylP x a) = (1/2)*freeP (rho Γ δ) a := by
  have k (j : Fin n) : x j.succ-x j.castSucc = δ := by rw [h];simp
  have t : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun j => sub_pos.mp (by rw [k];exact u)
  rw [priorRestriction p x t a]
  simp only [piecesP,k,freeP]

def pinnedP (T : ℝ) (b c : Bool) := {y | bitP y (-T) = b ∧ bitP y T = c}

theorem pinMeas (T : ℝ) (b c : Bool) : MeasurableSet (pinnedP T b c) :=
  (measurableSet_eq_fun (bitMeas (-T)) measurable_const).inter
    (measurableSet_eq_fun (bitMeas T) measurable_const)

theorem pinMass (p : RateP Γ μ) (t : 0 < T) (b c : Bool) :
    μ.real (pinnedP T b c) = (1/2)*step (rho Γ (T- -T)) b c := by
  let x : SiteX 0 → ℝ := fun _ => -T
  let a : Spins 0 := fun _ => b
  have h : StrictMono x := by
    intro i j l
    have k := Fin.lt_def.mp l
    have u : i.val < 1 := i.isLt
    have v : j.val < 1 := j.isLt
    omega
  have z := p.inc x a T c h (by unfold x;linarith)
  rwa [eventZero,p.fair,poissonTransition] at z

theorem pinPositive (p : RateP Γ μ) (r : 0 < Γ) (t : 0 < T) (b c : Bool) :
    0 < μ.real (pinnedP T b c) := by
  rw [pinMass p t]
  exact mul_pos (by norm_num) (step_pos (rho_range r (by linarith)) _ _)

theorem bridgeRestriction (p : RateP Γ μ) (t : 0 < T)
    (o : StrictMono x) (a : Spins n) (v : x 0 = -T) (w : x (Fin.last n) = T) :
    let S := pinnedP T (a 0) (a (Fin.last n))
    μ.real (cylP x a ∩ S) / μ.real S =
      piecesP Γ x a / step (rho Γ (T- -T)) (a 0) (a (Fin.last n)) := by
  intro S
  have f : cylP x a ⊆ S := by
    intro y e
    change sampleP x y = a at e
    have u (j) : bitP y (x j) = a j := congrFun e j
    exact ⟨by rw [← v];exact u _,by rw [← w];exact u _⟩
  rw [inter_eq_left.mpr f,priorRestriction p x o a]
  unfold S
  rw [pinMass p t,mul_div_mul_left _ _ (by norm_num)]

end Marked
end
end

#print Marked.RateP
#check Marked.bitMeas
#print axioms Marked.bitMeas
#check Marked.bitPath
#print axioms Marked.bitPath
#check Marked.bitAE
#print axioms Marked.bitAE
#check Marked.bitRight
#print axioms Marked.bitRight
#check Marked.parityP
#print axioms Marked.parityP
#check Marked.poissonTransition
#print axioms Marked.poissonTransition
#check Marked.transitionSum
#print axioms Marked.transitionSum
#check Marked.bridgeCompose
#print axioms Marked.bridgeCompose
#check Marked.sampleMeas
#print axioms Marked.sampleMeas
#check Marked.cylinderMeas
#print axioms Marked.cylinderMeas
#check Marked.eventZero
#print axioms Marked.eventZero
#check Marked.cylinderStep
#print axioms Marked.cylinderStep
#check Marked.priorRestriction
#print axioms Marked.priorRestriction
#check Marked.priorMesh
#print axioms Marked.priorMesh
#check Marked.pinMeas
#print axioms Marked.pinMeas
#check Marked.pinMass
#print axioms Marked.pinMass
#check Marked.pinPositive
#print axioms Marked.pinPositive
#check Marked.bridgeRestriction
#print axioms Marked.bridgeRestriction
