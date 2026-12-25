import IUPrimeExtensionIdealCore

/-! Least-Supports.tex 514–530, 559–566. Literal replacement in
dependent products. The mask can be any subset of ℕ. -/
open Set Function Filter Topology
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling
noncomputable section

variable {X : ℕ → Type*} {Y : Type*}

def splice (a : Set ℕ) (x y : ∀ i, X i) (i : ℕ) : X i := if i ∈ a then y i else x i

def readPair (f : (∀ i, X i) → Y) (a : Cantor) (p : (∀ i, X i) × (∀ i, X i)) : Y × Y :=
  (f p.1, f (splice (bitsSupport a) p.1 p.2))

theorem common_fresh {a b : Set ℕ} (h : b ⊆ a) (x y z : ∀ i, X i) :
    splice a (splice b x y) z = splice a x z := by
  funext i
  by_cases hb : i ∈ b
  · simp [splice,h hb]
  · simp [splice,hb]

theorem successive (a b : Set ℕ) (x y z : ∀ i, X i) :
    splice b (splice a x y) z = splice (a ∪ b) x (splice b y z) := by
  funext i
  by_cases hb : i ∈ b <;> simp [splice,hb]

theorem splice_id (a : Set ℕ) (x : ∀ i, X i) : splice a x x = x := by
  funext i
  simp [splice]

theorem splice_empty (x y : ∀ i, X i) : splice ∅ x y = x := by
  funext i
  simp [splice]

theorem splice_univ (x y : ∀ i, X i) : splice univ x y = y := by
  funext i
  simp [splice]

variable [∀ i, TopologicalSpace (X i)]

theorem continuous_splice_code (x y : ∀ i, X i) :
    Continuous (fun a : Cantor => splice (bitsSupport a) x y) := by
  apply continuous_pi
  intro i
  let d (t : Bool) := if t then y i else x i
  have e : (fun a : Cantor => splice (bitsSupport a) x y i) = d ∘ fun a => a i := by
    funext a
    cases h : a i <;> simp [splice,bitsSupport,d,h]
  rw [e]
  exact (continuous_of_discreteTopology (f := d)).comp (continuous_apply i)

theorem continuous_splice (a : Set ℕ) :
    Continuous (fun p : (∀ i, X i) × (∀ i, X i) => splice a p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ a <;> simp only [splice,h,ite_false,ite_true] <;> fun_prop

def swapMask (a : Set ℕ) :
    ((∀ i, X i) × (∀ i, X i)) ≃ₜ ((∀ i, X i) × (∀ i, X i)) where
  toFun p := (splice a p.1 p.2,splice a p.2 p.1)
  invFun p := (splice a p.1 p.2,splice a p.2 p.1)
  left_inv p := by
    ext i <;> by_cases h : i ∈ a <;> simp [splice,h]
  right_inv p := by
    ext i <;> by_cases h : i ∈ a <;> simp [splice,h]
  continuous_toFun := (continuous_splice a).prodMk ((continuous_splice a).comp continuous_swap)
  continuous_invFun := (continuous_splice a).prodMk ((continuous_splice a).comp continuous_swap)

theorem isOpenMap_splice (a : Set ℕ) :
    IsOpenMap (fun p : (∀ i, X i) × (∀ i, X i) => splice a p.1 p.2) :=
  isOpenMap_fst.comp (swapMask a).isOpenMap

omit [∀ i, TopologicalSpace (X i)] in
theorem surjective_splice (a : Set ℕ) :
    Surjective (fun p : (∀ i, X i) × (∀ i, X i) => splice a p.1 p.2) :=
  fun x => ⟨(x,x),splice_id a x⟩

end
#print axioms common_fresh
#print axioms successive
#print axioms continuous_splice_code
#print axioms continuous_splice
#print axioms isOpenMap_splice
#print axioms surjective_splice
end InvariantsUniversality.Resampling
