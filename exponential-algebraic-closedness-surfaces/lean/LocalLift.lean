module
public import Barrier
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n : ℕ} {V K : Set (Point n)} {R : Point n → Prop}

theorem energy_low (y : Vec n) : ‖y‖^2 ≤ energy y := by
  have hn := energy_nonneg y
  have h : ‖y‖ ≤ Real.sqrt (energy y) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact (Real.le_sqrt (norm_nonneg _) hn).mpr
      (Finset.single_le_sum (f := fun j => ‖y j‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  exact (Real.le_sqrt (norm_nonneg _) hn).mp h

theorem Window.small (W : Window V R) :
    Tendsto (fun j => W.D j (W.v j)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  filter_upwards [W.approx _ he,Metric.tendsto_nhds.mp W.centre _ he] with j hj hx
  simp only [dist_zero_right] at hx ⊢
  exact (norm_le_norm_sub_add (W.D j (W.v j)) _).trans_lt
    ((add_lt_add (hj _ (W.test j)) hx).trans_eq (add_halves ε))

/-- A regular open set defined by an ambient polynomial. -/
def GoodRegular (V : Set (Point n)) (p : Point n) :=
  ∃ f, Poly f ∧ f (coords p) ≠ 0 ∧ ∀ q ∈ V, f (coords q) ≠ 0 → RegularAt V q

theorem poly_hol {f : (Coord n → ℂ) → ℂ} (hf : Poly f) :
    Differentiable ℂ (fun p : Point n => f (coords p)) := by
  induction hf with
  | c => exact differentiable_const _
  | x i =>
    cases i with
    | inl j => exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ => ℂ) j).comp differentiable_fst
    | inr j => exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ => ℂ) j).comp differentiable_snd
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem GoodRegular.test {p : Point n} (h : GoodRegular V p) (hsub : K ⊆ V) :
    RegularTest V K p := by
  obtain ⟨f,hf,hp,hreg⟩ := h
  exact ⟨fun q => f (coords q),(poly_hol hf).continuous.continuousOn,hp,
    fun q hq he => ⟨hreg q (hsub hq) he,Eventually.of_forall (poly_hol hf)⟩⟩

theorem Window.separation (W : Window V R) :
    ∀ᶠ j in atTop, 32 * energy (W.D j (W.v j)) < (W.radius/2)^2 ∧
      ∀ q ∈ W.K j, energy (W.D j q) < (W.radius/2)^2 → W.K j ∈ 𝓝[V] q := by
  have hr := W.pos
  have h : Tendsto (fun j => 32 * energy (W.D j (W.v j))) atTop (𝓝 0) := by
    have hh := (continuous_energy.continuousAt.tendsto.comp W.small).const_mul 32
    simpa only [Function.comp_def,show energy (0:Vec n) = 0 by simp [energy],mul_zero] using hh
  have hp : 0 < W.radius/2 := by positivity
  filter_upwards [h.eventually_lt_const (pow_pos hp 2),W.approx _ hp] with j hj he
  refine ⟨hj,fun q hq hlt => ?_⟩
  by_contra hn
  have hnorm : ‖W.D j q‖ < W.radius/2 := by
    have h1 := (energy_low _).trans_lt hlt
    nlinarith
  have h2 := W.edge j q hq hn
  have h3 := norm_le_norm_sub_add (W.Z j q) (W.D j q)
  rw [norm_sub_rev] at h3
  linarith [he q hq]

/-- Local persistence even if the centers themselves are singular.
No holomorphic arc in a singular germ is assumed. -/
theorem Window.lift (W : Window V R)
    (h : ∃ᶠ j in atTop, ∃ᶠ p in 𝓝[V] (W.v j), GoodRegular V p) :
    Served V R := by
  obtain ⟨j,hj,hs,hb⟩ := (h.and_eventually W.separation).exists
  have hi := hb _ (W.test j) (by linarith [energy_nonneg (W.D j (W.v j))])
  have ht : Tendsto (fun p => 32 * energy (W.D j p)) (𝓝[W.K j] (W.v j))
      (𝓝 (32 * energy (W.D j (W.v j)))) :=
    (continuous_energy.continuousAt.tendsto.comp (W.continuous j _ (W.test j))).const_mul 32
  obtain ⟨p,hp,hk,hl⟩ := (hj.and_eventually
    ((show ∀ᶠ p in 𝓝[V] (W.v j), p ∈ W.K j from hi).and
      ((ht.mono_left (nhdsWithin_le_iff.mpr hi)).eventually_lt_const hs))).exists
  obtain ⟨q,hq,hz⟩ := barrier_zero (W.compact j) hk (hp.test (W.sub j)) (W.continuous j)
    (fun q hq he => hb q hq (he.trans_lt hl)) (W.hol j)
  have e := (W.graph_eq j q hq).mp hz
  exact ⟨q.1,e ▸ W.sub j hq,e ▸ W.good j q hq⟩
end EAC.ResultI
end
