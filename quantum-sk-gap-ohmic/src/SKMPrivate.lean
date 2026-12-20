module
public import SKMBatch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

variable {hb : 0 < β} {z : ↥Band}

theorem private_cut (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ)
    (j : ℕ) (h : meshIndex k z ≤ j) :
    slabMass (overlapMarginal ρ) k j = 1 := by
  have v : {u : ↥Band | u.val < level k (j+1)} =ᵐ[overlapMarginal ρ] Set.univ := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact propext (iff_of_true (lt_of_le_of_lt (a.2.1 y hy).2 (lt_of_not_ge
      (mt (mesh_slice k j z).mpr h.not_gt))) (Set.mem_univ y))
  exact (measureReal_congr v).trans probReal_univ

theorem private_keys (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k m : ℕ) :
    Function.Injective (keys k (meshIndex k z) m x) := by
  intro i j w
  rcases (key_together hg hb s hx _ _ _ _).mp w with e|u
  · exact e
  by_contra e
  exact (show z.val < level k (meshIndex k z+1) from
    lt_of_not_ge (mt (mesh_slice _ _ _).mpr (lt_irrefl _))).not_ge
    (u.trans (a.2.1 _ (every_pair_support s hx (Fin.val_ne_of_ne e))).2)

theorem private_term (h : boundedBranch L F) (i : Function.Injective c)
    (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ] :
    sampledTerm c r μ F id = bundle c r (lossMom μ F) := by
  have u : Tame (fun z => ∏ j, markLoss c r F z j) :=
    prod_tame _ (fun j => markLoss_tame h c r j)
  change (∫ z, ∏ j, markLoss c r F z j ∂(white _).prod (iidPaths μ m)) = _
  rw [integral_prod _ (tame_int u)]
  apply integral_congr_ae
  filter_upwards with g
  let G := fun j p => lossY (-F (field r g (c j)) p)
  change (∫ y, ∏ j, G j (y j) ∂iidPaths μ m) = blocks c _
  rw [iidPaths,integral_fintype_prod_eq_prod G,blocks,used,prod_image i.injOn]
  refine Finset.prod_congr rfl fun j _ => ?_
  have t : copies c (c j) = 1 := by
    have w : Finset.univ.filter (fun x => c x = c j) = {j} := Finset.ext fun _ => by simp [i.eq_iff]
    rw [copies,w,Finset.card_singleton]
  simp [t,plug,lossMom,G]

theorem private_mix (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (k m : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : boundedBranch L F) :
    mixKeys ρ k (fun c : Pattern m (meshIndex k z) => sampledTerm c r μ F id) =
      mixKeys ρ k (fun c : Pattern m (meshIndex k z) => bundle c r (lossMom μ F)) := by
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  exact private_term h (private_keys hg hb s hx a k m) r μ

-- REPORTS
end SK
end
end
#check SK.private_cut
#print axioms SK.private_cut
#check SK.private_keys
#print axioms SK.private_keys
#check SK.private_term
#print axioms SK.private_term
#check SK.private_mix
#print axioms SK.private_mix
