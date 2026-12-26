import IU1077Contraction
set_option autoImplicit false
open scoped RealInnerProductSpace Classical Topology
namespace IU1077.Cap
noncomputable section
open Function Filter

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : E →* V ≃ₗᵢ[ℝ] V)

theorem fixed_limit {f : ℕ → V} {v : V} (hv : Tendsto f atTop (𝓝 v)) (g : E)
    (hf : ∀ i, ρ g (f i) = f i) : ρ g v = v := by
  have h := (ρ g).continuous.continuousAt.tendsto.comp hv
  have he : ρ g ∘ f = f := funext hf
  rw [he] at h
  exact tendsto_nhds_unique h hv

theorem fixed_all {v : V} (ha : Ax ρ v) (hb : Bx ρ v) : ∀ g, ρ g v = v := by
  let H : Subgroup E := {
    carrier := {g | ρ g v = v}
    one_mem' := act_one ρ v
    mul_mem' := by
      intro g h hg hh
      change ρ (g*h) v = v
      rw [act_mul,show ρ h v = v from hh]
      exact hg
    inv_mem' := by
      intro g hg
      change ρ g⁻¹ v = v
      apply (ρ g).injective
      rw [← act_mul,mul_inv_cancel,act_one]
      exact Eq.symm hg }
  have hs (i : Letter) : gen i ∈ H := by
    cases i with
    | X => exact hb.1
    | Y => exact hb.2.1
    | Z => exact hb.2.2
    | T => exact ha.2
    | R => exact ha.1
  exact PresentedGroup.generated_by rels H hs

variable [CompleteSpace V]

theorem converge (w : V) (hw : Bx ρ w) :
    ∃ u, dist w u ≤ 100 * err ρ w ∧ ∀ g, ρ g u = u := by
  have hr : (99/100:ℝ) < 1 := by norm_num
  have h (i : ℕ) : dist (iter ρ w i) (iter ρ w (i+1)) ≤ err ρ w * (99/100)^i :=
    (contraction ρ _ (iter_B ρ w hw i)).1.trans (rate ρ w hw i)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr h)
  have he : Tendsto (fun i => err ρ (iter ρ w i)) atTop (𝓝 0) := by
    have h' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).const_mul (err ρ w)
    rw [mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => norm_nonneg _) (rate ρ w hw)
  have hv : Tendsto (fun i => avg ρ Awords (iter ρ w i)) atTop (𝓝 u) := by
    have hd := tendsto_iff_norm_sub_tendsto_zero.mp hu
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := he.add hd
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _)
      (fun i => norm_sub_le_norm_sub_add_norm_sub _ (iter ρ w i) _)
  refine ⟨u,?_,fixed_all ρ
    ⟨fixed_limit ρ hv r (fun i => (A_fixed ρ _).1),
      fixed_limit ρ hv t (fun i => (A_fixed ρ _).2)⟩
    ⟨fixed_limit ρ hu x (fun i => (iter_B ρ w hw i).1),
      fixed_limit ρ hu y (fun i => (iter_B ρ w hw i).2.1),
      fixed_limit ρ hu z (fun i => (iter_B ρ w hw i).2.2)⟩⟩
  have he' := dist_le_of_le_geometric_of_tendsto _ _ hr h hu 0
  rw [iter,pow_zero,mul_one] at he'
  exact he'.trans (le_of_eq (by ring))

/-- The finite pair uses all words in the two vertex averages. -/
def test : Finset E := Awords.toFinset ∪ Bwords.toFinset

theorem real_pair (v : V) (hv : v ≠ 0)
    (h : ∀ g ∈ test, ‖ρ g v - v‖ < (1/300:ℝ) * ‖v‖) :
    ∃ u, u ≠ 0 ∧ ∀ g, ρ g u = u := by
  let w := avg ρ Bwords v
  let p := avg ρ Awords v
  have ha : ‖p-v‖ ≤ (1/300:ℝ)*‖v‖ :=
    avg_move ρ (by rw [A_len]; decide) _ _ fun g hg =>
      (h g (Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hg)))).le
  have hb : ‖w-v‖ ≤ (1/300:ℝ)*‖v‖ :=
    avg_move ρ (by rw [B_len]; decide) _ _ fun g hg =>
      (h g (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hg)))).le
  have hc : err ρ w ≤ 2*(1/300:ℝ)*‖v‖ := by
    apply (nearest_A ρ w p (A_fixed ρ v)).trans
    apply (norm_sub_le_norm_sub_add_norm_sub p v w).trans
    rw [norm_sub_rev v w]
    linarith
  obtain ⟨u,hu,hi⟩ := converge ρ w (B_fixed ρ v)
  refine ⟨u,?_,hi⟩
  intro hzero
  rw [hzero,dist_zero_right] at hu
  have hh := norm_sub_le_norm_sub_add_norm_sub v w (0 : V)
  rw [sub_zero,sub_zero,norm_sub_rev v w] at hh
  linarith [norm_pos_iff.mpr hv]

end

/-- Complex unitary representations, on the original recipient's
carrier universe, use the real part of the given inner product. -/
theorem property : Kazhdan E := by
  refine ⟨test,1/300,by norm_num,?_⟩
  intro V n s h ρ v hv ha
  let := InnerProductSpace.complexToReal (G := V)
  let τ : E →* V ≃ₗᵢ[ℝ] V := {
    toFun g := {
      toLinearEquiv := (ρ g).toLinearEquiv.restrictScalars ℝ
      norm_map' := (ρ g).norm_map }
    map_one' := LinearIsometryEquiv.ext fun a => by
      change ρ 1 a = a
      rw [map_one]
      rfl
    map_mul' := fun g l => LinearIsometryEquiv.ext fun a => by
      change ρ (g*l) a = ρ g (ρ l a)
      rw [map_mul]
      rfl }
  exact real_pair τ v hv ha

theorem kernel_property : Kazhdan Seed := seed_transport property

end
end IU1077.Cap
