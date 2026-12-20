module
public import SKTPriceIdentity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def meshFee (β : ℝ) (α : Measure ↥Band) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), levelFee (slabMass α k j) (treeSlope β k j)

theorem slab_order [IsProbabilityMeasure α] (k j : ℕ) :
    slabMass α k j ≤ slabMass α k (j+1) :=
  measureReal_mono fun _ hz => (show _ < level k (j+1) from hz).trans_le
    (level_mono _ (Nat.le_succ _))

theorem price_affine (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k : ℕ) :
    scalarPrice Γ β X α k = numeratorSteps Γ β X α k - (0 + -β^2/4 +
      ∑ j ∈ Finset.range (k+1), slabMass α k j * treeSlope β k j ^ 2/2) := by
  rw [scalarPrice,denominatorSteps,tower_affine (w:=slabMass α k) (fun _ => measureReal_nonneg)]
  rfl

set_option maxHeartbeats 900000 in
theorem finite_competitor (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : LeafCode m, trialPrice Γ β X k n c ≤
      (n:ℝ) * scalarPrice Γ β X α k + Real.sqrt n * meshFee β α k := by
  let N := Real.sqrt n
  let w := slabMass α k
  let r := treeSlope β k
  let A := fun j => treeArity (N*r j*w j)
  have u (j) : 0 ≤ w j := measureReal_nonneg
  have h : 1 ≤ N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have a (j) (e : w j = 0) : A j = 1 := by simp [A,e,arity_zero]
  obtain ⟨m,hm,c,hc,hy⟩ := regular_tree n (k+1) (terminal_controlled hg hb X)
    w (treeSite β k) (fun j => N*r j) A u (fun _ => measureReal_le_one)
    (slab_order k) (fun _ => arity_pos _) a le_rfl (u 0)
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,hm,c,?_⟩
  specialize hy 0
  rw [logCap,if_pos rfl] at hy
  simp only [Pi.zero_apply,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hy
  have hj := tree_budget (w:=w) (r:=r) h (k+1) u (fun _ => Real.sqrt_nonneg _)
  rw [show N^2 = (n:ℝ) from Real.sq_sqrt (by positivity)] at hj
  rw [trial_identity hg hb,price_affine]
  unfold numeratorSteps meshFee
  unfold A N w r treeSite treeSlope at *
  linarith only [hc,hy,hj]

-- REPORTS
end SK
end
end
#check SK.slab_order
#print axioms SK.slab_order
#check SK.price_affine
#print axioms SK.price_affine
#check SK.finite_competitor
#print axioms SK.finite_competitor
