module
public import CornerPower14
public import BandJet14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14

structure Leaf where
  count : ℕ
  idx : ℕ
  pow : ℕ

def step (d : ℕ) (s : Leaf) : List Leaf :=
  [⟨s.count*s.pow,s.idx,s.pow-1⟩,⟨s.count*d,s.idx+1,d-1+s.pow⟩]

def leaves (d : ℕ) : ℕ → List Leaf
  | 0 => [⟨1,0,0⟩]
  | k+1 => (leaves d k).flatMap (step d)

theorem invariant {d k : ℕ} (hd : 0 < d) {s : Leaf} (hs : s ∈ leaves d k) :
    s.count = 0 ∨ (s.idx ≤ k ∧ s.pow+k = d*s.idx) := by
  induction k generalizing s with
  | zero =>
    simp only [leaves,List.mem_singleton] at hs
    subst s
    simp
  | succ k ih =>
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hs
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp only
    · rcases ih hb with hz|⟨h1,h2⟩
      · simp [hz]
      by_cases p : b.pow = 0
      · simp [p]
      exact .inr ⟨by omega, by omega⟩
    · rcases ih hb with hz|⟨h1,h2⟩
      · simp [hz]
      exact .inr ⟨by omega, by rw [Nat.mul_succ];omega⟩

def total {I : Type} : List I → (I → ℝ) → ℝ
  | [],_ => 0
  | i :: l,f => f i + total l f

theorem total_add {I : Type} (l : List I) (f g : I → ℝ) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [total,ih];ring

theorem total_mul {I : Type} (l : List I) (c : ℝ) (f : I → ℝ) :
    total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [total,ih];ring

theorem total_append {I : Type} (l m : List I) (f : I → ℝ) :
    total (l++m) f = total l f + total m f := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [List.cons_append,total,ih];ring

theorem total_flat {I J : Type} (l : List I) (s : I → List J) (f : J → ℝ) :
    total (l.flatMap s) f = total l (fun i => total (s i) f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,total,total_append,ih]

theorem total_zero {I : Type} (xs : List I) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total,ih,add_zero]

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → ℝ) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons i l ih => simp only [total,total_add,ih]

theorem total_deriv {I : Type} {a : ℝ} (xs : List I) (f : I → ℝ → ℝ) (g : I → ℝ)
    (h : ∀ i ∈ xs, HasDerivAt (f i) (g i) a) :
    HasDerivAt (fun t => total xs (fun i => f i t)) (total xs g) a := by
  induction xs with
  | nil => exact hasDerivAt_const a 0
  | cons i xs ih =>
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem total_congr {I : Type} {f g : I → ℝ} (l : List I) (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [total]
    rw [h i (by simp),ih fun j hj => h j (by simp [hj])]

theorem total_abs {I : Type} (xs : List I) (f b : I → ℝ) (h : ∀ i ∈ xs, |f i| ≤ b i) :
    |total xs f| ≤ total xs b := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    exact (abs_add_le ..).trans (add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

end EAC.ResultI.Count.HP.Geo.Corner14
end
