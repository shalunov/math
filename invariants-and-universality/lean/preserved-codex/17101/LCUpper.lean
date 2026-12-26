import HostCategory
import Mathlib.SetTheory.Cardinal.Continuum

/-!
## The separable locally compact upper bound in Theorem 17.10.1

We code a dense sequence beginning at the identity by the rational cuts of
the distances from products of two entries to a third. This includes the
ordinary distance matrix and allows repeated entries in the sequence.
-/
namespace IU17101

open scoped Cardinal

/-- Left invariance identifies the given uniformity with the left uniformity.
Local compactness then gives completeness by translation of a compact neighborhood. -/
theorem MG.complete (G : MG) : CompleteSpace G := by
  have hdist (x y : G) : dist (x⁻¹ * y) 1 = dist x y := by
    rw [← G.eligible.left x (x⁻¹ * y) 1, mul_inv_cancel_left, mul_one, dist_comm]
  have : IsLeftUniformGroup G := by
    refine { uniformity_eq := ?_ }
    apply Metric.uniformity_basis_dist.eq_of_same_basis
    have h := (Metric.nhds_basis_ball (x := (1 : G))).comap (fun p : G × G ↦ p.1⁻¹ * p.2)
    simpa only [Metric.ball, Set.preimage_ofPred_eq, hdist] using h
  exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G

namespace LCCode

noncomputable def sample (G : MG) : ℕ → G
  | 0 => 1
  | n + 1 => TopologicalSpace.denseSeq G n

theorem dense (G : MG) : DenseRange (sample G) := by
  apply Dense.mono _ (TopologicalSpace.denseRange_denseSeq G)
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

def code (G : MG) : Set (ℕ × ℕ × ℕ × ℚ) :=
  {p | (p.2.2.2 : ℝ) < dist (sample G p.1 * sample G p.2.1) (sample G p.2.2.1)}

theorem triple {G H : MG} (heq : code H = code G) (i j k : ℕ) :
    dist (sample H i * sample H j) (sample H k) =
      dist (sample G i * sample G j) (sample G k) := by
  apply eq_of_forall_rat_lt_iff_lt
  intro q
  change (i, j, k, q) ∈ code H ↔ (i, j, k, q) ∈ code G
  rw [heq]

theorem pair {G H : MG} (heq : code H = code G) (j k : ℕ) :
    dist (sample H j) (sample H k) = dist (sample G j) (sample G k) := by
  simpa only [sample, one_mul] using triple heq 0 j k

/-- First define an isometry on the range of the dense sequence by choosing
one index per point. Preservation of distances makes the choice immaterial. -/
theorem extend {G H : MG} (heq : code H = code G) :
    ∃ f : G → H, Continuous f ∧ ∀ i, f (sample G i) = sample H i := by
  have : CompleteSpace H := H.complete
  let D := Set.range (sample G)
  have hd : Dense D := dense G
  choose idx hidx using fun x : D => x.property
  let e : D → H := fun x => sample H (idx x)
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (sample H (idx x)) (sample H (idx y)) = dist x.val y.val
    rw [pair heq, hidx, hidx]
  refine ⟨hd.extend e, (hd.uniformContinuous_extend he.uniformContinuous).continuous, ?_⟩
  intro i
  let x : D := ⟨sample G i, i, rfl⟩
  refine (hd.extend_of_ind he.uniformContinuous x).trans ?_
  apply dist_eq_zero.mp
  change dist (sample H (idx x)) (sample H i) = 0
  rw [pair heq, hidx]
  exact dist_self _

/-- The distance matrix extends by continuity. The three-variable matrix
then forces preservation of multiplication by taking the third point to be the product. -/
theorem receives {G H : MG} (heq : code H = code G) : Receives H G := by
  obtain ⟨f, hf, hsample⟩ := extend heq
  have hpair : ∀ x y : G, dist (f x) (f y) = dist x y := by
    refine isClosed_property2 (dense G) ?_ ?_
    · exact isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    · intro i j
      rw [hsample, hsample, pair heq]
  have htriple : ∀ x y z : G, dist (f x * f y) (f z) = dist (x * y) z := by
    refine isClosed_property3 (dense G) ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro i j k
      rw [hsample, hsample, hsample, triple heq]
  have hmul (x y : G) : f (x * y) = f x * f y := by
    apply Eq.symm
    rw [← dist_eq_zero, htriple, dist_self]
  exact ⟨MonoidHom.mk' f hmul, Isometry.of_dist_eq hpair⟩

end LCCode

/-- One representative for each realized code suffices as a host. -/
theorem lc_upper : ∃ (I : Type) (H : I → MG), #I ≤ 𝔠 ∧ ∀ G : MG, ∃ i, Receives (H i) G := by
  let I := Set.range LCCode.code
  choose H hH using fun i : I => i.property
  refine ⟨I, H, ?_, ?_⟩
  · apply (Cardinal.mk_set_le I).trans
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0]
  · intro G
    let i : I := ⟨LCCode.code G, G, rfl⟩
    exact ⟨i, LCCode.receives (hH i)⟩

end IU17101
