module
public import HeightAtlas14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

theorem iter_finite {f : ℝ → ℝ} {x : ℝ} (k n : ℕ) (h : ContDiffAt ℝ (k+n : ℕ) f x) :
    ContDiffAt ℝ n (iteratedDeriv k f) x := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply (ih (n+1) (by simpa only [show k+(n+1)=k+1+n by omega] using h)).derivWithin
    simp

theorem finite_iter_sign {f : ℝ → ℝ} {k : ℕ} {c : Fin 3}
    (ha : ∀ t ∈ Ioo (0:ℝ) 2, ContDiffAt ℝ (k+1 : ℕ) f t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 2, sgn3 (iteratedDeriv (k+1) f t) = c) :
    MonotoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2) := by
  let D := Ioo (0:ℝ) 2
  have H (t) (ht : t ∈ D) : DifferentiableAt ℝ (iteratedDeriv k f) t :=
    (iter_finite k 1 (ha t ht)).differentiableAt (by simp)
  have hc : ContinuousOn (iteratedDeriv k f) D := fun t ht => (H t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (iteratedDeriv k f) (interior D) :=
    fun t ht => (H t (interior_subset ht)).differentiableWithinAt
  by_cases hh : c = 0
  · right; apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hc hdiff
    intro t ht
    have hs := hd t (interior_subset ht)
    rw [iteratedDeriv_succ,hh] at hs
    by_contra! hp;simp [sgn3,not_lt_of_ge hp.le,hp.ne'] at hs
  left; apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hc hdiff
  intro t ht
  have hs := hd t (interior_subset ht)
  rw [iteratedDeriv_succ] at hs
  by_contra! hp
  exact hh (by simpa [sgn3,hp] using hs.symm)

theorem finite_profile {r B : ℕ} {f : ℝ → ℝ}
    (hval : ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ 1) (hder : ∀ t ∈ Ioo (0:ℝ) 2, |deriv f t| ≤ B)
    (ha : ∀ t ∈ Ioo (0:ℝ) 2, ContDiffAt ℝ r f t)
    (hm : ∀ j, 2 ≤ j → j ≤ r → MonotoneOn (iteratedDeriv j f) (Ioo (0:ℝ) 2) ∨
      AntitoneOn (iteratedDeriv j f) (Ioo (0:ℝ) 2)) : Profile r B (fun j => iteratedDeriv j f) := by
  refine ⟨by simpa using hval,by simpa using hder,?_,hm⟩
  intro j hj t ht
  rw [iteratedDeriv_succ]
  exact ((iter_finite j 1 ((ha t ht).of_le (by exact_mod_cast hj))).differentiableAt (by simp)).hasDerivAt

theorem finite_power {r : ℕ} (hr : 0 < r) (B : ℕ) :
    ∃ C : ℕ, ∀ f : ℝ → ℝ,
      (∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ 1) → (∀ t ∈ Ioo (0:ℝ) 2, |deriv f t| ≤ B) →
      (∀ t ∈ Ioo (0:ℝ) 2, ContDiffAt ℝ r f t) →
      (∀ k, 2 ≤ k → k ≤ r → MonotoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2)) →
      ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1, |iteratedDeriv j (fun z => f (z^r)) t| ≤ C := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1 + major r B i.val 0 0)
  refine ⟨C,?_⟩
  intro f hv hd ha hm j hj t ht
  have h := finite_profile hv hd ha hm
  have he := actual_flow h hj ht
  simp only [iteratedDeriv_zero] at he
  rw [he]
  have h' := hC (mem_range_self (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (r+1)))
  exact (full_bound h hr ht _ hj).trans (by exact_mod_cast h')

theorem rel_smooth {m : ℕ} {G : Space 2 → Space 2} {f : Space 2 → ℝ} {D : Set (Space 2)}
    (dom : ∀ u, twice u → G u ∈ D)
    (hloc : ∀ v ∈ D, ∃ h : Space 2 → ℝ, ContDiffAt ℝ m h v ∧ f =ᶠ[𝓝[D] v] h)
    (hg : ∀ u, twice u → ContDiffAt ℝ m G u) {u} (hu : twice u) : ContDiffAt ℝ m (f ∘ G) u := by
  obtain ⟨h,ha,he⟩ := hloc _ (dom u hu)
  have hInto : Tendsto G (𝓝 u) (𝓝[D] (G u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hg u hu).continuousAt,?_⟩
    filter_upwards [twice_open.mem_nhds hu] with z hz;exact dom _ hz
  exact (ha.comp u (hg u hu)).congr_of_eventuallyEq (he.comp_tendsto hInto)
end EAC.ResultI.Count.HP.Uniform.Trace14
end
