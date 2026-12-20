module
public import SKMFiniteUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Fin m → ℝ} {Y : J → Fin m → ℝ} {Q : Fin m → Fin m → ℝ}
variable {ν : Measure (Fin m)} [IsProbabilityMeasure ν]

abbrev LeafCode (m : ℕ) := Fin m → ℕ → ℕ

def sameStart (c : LeafCode m) (i j : Fin m) (l : ℕ) :=
  ∀ t < l, c i t = c j t

def leafCut (c : LeafCode m) (i : Fin m) (l : ℕ) :=
  Finset.univ.filter fun j => sameStart c i j l

def trialDepth (k : ℕ) (c : LeafCode m) (i j : Fin m) :=
  Nat.findGreatest (sameStart c i j) (k+1)

def trialLoad (k : ℕ) (c : LeafCode m) (B : ℕ → ℝ)
    (e : Fin (k+1) × Finset (Fin m)) (i : Fin m) :=
  if leafCut c i (e.1.val+1) = e.2 then Real.sqrt (B (e.1.val+1) - B e.1) else 0

theorem leaf_eq (c : LeafCode m) (i j : Fin m) (l : ℕ) :
    leafCut c i l = leafCut c j l ↔ sameStart c i j l := by
  constructor
  · intro h
    have a : j ∈ leafCut c i l := by
      rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩
    exact (Finset.mem_filter.mp a).2
  intro h
  ext a
  rw [leafCut,leafCut,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  exact ⟨fun b t v => (h t v).symm.trans (b t v),fun b t v => (h t v).trans (b t v)⟩

theorem leaf_match (c : LeafCode m) (i j : Fin m) (l : Fin (k+1)) :
    leafCut c i (l.val+1) = leafCut c j (l.val+1) ↔ l.val < trialDepth k c i j := by
  rw [leaf_eq,trialDepth]
  constructor
  · intro h
    exact le_of_not_gt fun b => Nat.findGreatest_is_greatest b l.isLt h
  intro h
  have b := Nat.findGreatest_of_ne_zero (P:=sameStart c i j) (n:=k+1) rfl
    (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h))
  exact fun _ p => b _ (lt_of_lt_of_le p h)

theorem leaf_full (k : ℕ) (c : LeafCode m) (i : Fin m) :
    level k (trialDepth k c i i) = 1 := by
  rw [trialDepth,Nat.findGreatest_eq (P:=sameStart c i i) (by intro t _;rfl),level_top]

theorem leaf_cov (k : ℕ) (c : LeafCode m) (B : ℕ → ℝ) (a : B 0 = 0)
    (h : Monotone B) (i j : Fin m) :
    rowDot (trialLoad k c B) i j = B (trialDepth k c i j) := by
  have b : trialDepth k c i j ≤ k+1 := Nat.findGreatest_le _
  have u := cluster_sum B a b 1 1
  simp only [mul_one] at u
  simp only [rowDot,trialLoad,Fintype.sum_prod_type,mark_product]
  rw [← u]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_congr (leaf_match c i j l) rfl rfl,← sq,Real.sq_sqrt (sub_nonneg.mpr (h (Nat.le_succ _)))]

-- REPORTS
end SK
end
end
#check SK.leaf_eq
#print axioms SK.leaf_eq
#check SK.leaf_match
#print axioms SK.leaf_match
#check SK.leaf_full
#print axioms SK.leaf_full
#check SK.leaf_cov
#print axioms SK.leaf_cov
