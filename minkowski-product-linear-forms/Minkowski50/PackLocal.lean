module

public import Minkowski50.PackScale
public import Minkowski50.Torus

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real

variable {A : Mat n}

lemma gram_small {B : Mat n} {p : Pack n} (h : gram B p < 1)
    (u : Rows n p.k) : |minor (B*p.X) u| ≤ (p.k.factorial:ℝ)+1 := by
  have ht := minor_sq_le (B*p.X) u
  rw [Fintype.card_fin] at ht
  have hp : 0 ≤ (p.k.factorial:ℝ) := by positivity
  change vol (B*p.X) < 1 at h
  nlinarith [mul_le_mul_of_nonneg_left h.le hp,sq_nonneg (|minor (B*p.X) u|-1),
    sq_abs (minor (B*p.X) u)]

lemma small_bound {x : Euc n} {p : Pack n} (h : gram (dil A x) p < 1)
    (u : Rows n p.k) : fact x u * |minor (A*p.X) u| ≤ (p.k.factorial:ℝ)+1 := by
  have hm := gram_small h u
  rwa [scale_minor,abs_mul,abs_of_pos (show 0 < fact x u from Real.exp_pos _)] at hm

lemma local_marks (ha : A.det ≠ 0) (x : Euc n) :
    ∃ F : Finset (Mark A), ∀ᶠ y in 𝓝 x,
      ∀ v : Mark A, gram (dil A y) (rep v) < 1 → v ∈ F := by
  let D := fun (r : ℕ) (h : Rows n r) => ((r.factorial:ℝ)+1)/(fact x h/2)
  let F := finite_keys A ha D
  refine ⟨F.toFinset,?_⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ r ∈ Finset.range (n+1), ∀ h : Rows n r, fact x h/2 < fact y h := by
    apply (Filter.eventually_all_finset _).mpr
    intro r _
    apply Filter.eventually_all.mpr
    intro h
    exact (fact_cont h).continuousAt.eventually (Ioi_mem_nhds
      (half_lt_self (show 0 < fact x h from Real.exp_pos _)))
  filter_upwards [he] with y hy
  intro v hv
  rw [Set.Finite.mem_toFinset]
  intro h
  have hp : 0 < fact x h := Real.exp_pos _
  unfold D
  rw [le_div_iff₀ (half_pos hp),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (hy (rep v).k (Finset.mem_range.mpr (Nat.lt_succ_of_le (rep v).le)) h).le
    (abs_nonneg _)).trans (small_bound hv h)

lemma minimal_rank {B : Mat n} (hB : |B.det| = 1) {p : Pack n} (h : gram B p < 1) :
    0 < p.k ∧ p.k < n := by
  obtain ⟨k,X,hz,hf⟩ := p
  change vol (B*X) < 1 at h
  constructor
  · change 0 < k
    by_contra! hh
    have : k = 0 := by omega
    subst k
    simp [vol] at h
  · change k < n
    have hle : k ≤ n := by simpa using hf.size
    by_contra! hh
    have : k = n := by omega
    subst k
    rw [vol_right,vol,Matrix.det_mul,Matrix.det_transpose,←sq,←sq_abs,hB,one_pow,one_mul] at h
    exact h.not_ge (hz.det_ge hf)

end Inhomogeneous.Frame
end
