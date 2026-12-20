module
public import SKMirror

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {β : ℝ}

def selectPlan (f : ℝ → Cube n) (ts : List ℝ) : Plan n :=
  ts.map fun t => (t,fun q => if q = f t then (1:ℂ) else 0)

theorem select_order (f : ℝ → Cube n) (ts : List ℝ) (h : ts.Pairwise (· ≤ ·))
    {a b : ℝ} (ab : a ≤ b) (ht : ∀ t ∈ ts, t ∈ Icc a b) :
    ordered b a (selectPlan f ts) := by
  induction ts generalizing a with
  | nil => exact ab
  | cons t ts ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    obtain ⟨l,r⟩ := ht t List.mem_cons_self
    exact ⟨l,ih v r fun x hx => ⟨u x hx,(ht x (List.mem_cons_of_mem t hx)).2⟩⟩

theorem select_eval (f g : ℝ → Cube n) (ts : List ℝ) :
    observe f (selectPlan g ts) = if ∀ t ∈ ts, f t = g t then 1 else 0 := by
  induction ts with
  | nil => simp [selectPlan,observe]
  | cons t ts ih =>
    change (if f t = g t then (1:ℂ) else 0) * observe f (selectPlan g ts) = _
    rw [ih]
    by_cases h : f t = g t <;> simp [h]

def fillTimes (S : Finset ℝ) (g : ↥S → Cube n) (t : ℝ) : Cube n :=
  if h : t ∈ S then g ⟨t,h⟩ else fun _ => false

def testPlan (S : Finset ℝ) (F : (ℝ → Cube n) → ℝ) (g : ↥S → Cube n) : Plan n :=
  (0,fun _ => (F (fillTimes S g) : ℂ)) :: selectPlan (fillTimes S g) (S.sort (· ≤ ·))

theorem test_order (hb : 0 < β) {S : Finset ℝ} (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2))
    (F : (ℝ → Cube n) → ℝ) (g : ↥S → Cube n) : ordered (β/2) 0 (testPlan S F g) :=
  ⟨le_rfl,select_order _ _ (Finset.pairwise_sort ..) (half_pos hb).le
    fun t h => hs t ((Finset.mem_sort _).mp h)⟩

def DependsAt (S : Finset ℝ) (F : (ℝ → Cube n) → ℝ) : Prop :=
  ∀ f g, (∀ t ∈ S, f t = g t) → F f = F g

theorem test_eval {S : Finset ℝ} {F : (ℝ → Cube n) → ℝ} (hf : DependsAt S F)
    (f : ℝ → Cube n) : ∑ g : ↥S → Cube n, observe f (testPlan S F g) = (F f : ℂ) := by
  let r := fun t : ↥S => f t.val
  have e (g : ↥S → Cube n) :
      (∀ t ∈ S.sort (· ≤ ·), f t = fillTimes S g t) ↔ r = g := by
    simp only [Finset.mem_sort]
    constructor
    · intro a;ext t : 1
      simpa only [fillTimes,dif_pos t.property] using a t t.property
    · rintro rfl t ht
      simp [r,fillTimes,ht]
  have a : F f = F (fillTimes S r) := hf _ _ (by simpa using (e r).mpr rfl)
  simp only [testPlan,observe,select_eval,e,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact congrArg Complex.ofReal a.symm

-- REPORTS
end SK
end
end
#check SK.select_order
#print axioms SK.select_order
#check SK.select_eval
#print axioms SK.select_eval
#check SK.test_order
#print axioms SK.test_order
#check SK.test_eval
#print axioms SK.test_eval
