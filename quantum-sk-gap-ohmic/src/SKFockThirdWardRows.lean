module

public import SKFockThirdWardAlgebra

@[expose] public section

namespace SKFock

open scoped InnerProductSpace BigOperators

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Pull-through coefficient at a literal original Fock eigenstate. The
denominator at any true ground state is ≥ the positive mode frequency. -/
theorem original_ground_lower_row (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i j : I) (l : L) :
    (Ω l+(E j-E i))*⟪destroyOn Ω hΩ l (u i),b j⟫_ℝ =
      -g l*⟪spinZ (u i : Fock L),b j⟫_ℝ := by
  have hE (j : I) : coupled Ω hΩ Γ g (u j) = E j • (u j : Fock L) :=
    (hu j).symm ▸ he j
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (E i) (u i) (hE i) 3
  let a := powerTwoInDomain Ω hΩ (rawLower l (u i).1) (powerDomain_lower l hp)
  have ha : a.1=destroyOn Ω hΩ l (u i) := by
    apply lp.ext
    funext q
    exact (rawLower_at l (u i).1 q).trans (destroyOn_at Ω hΩ l (u i) q).symm
  have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) a (hE i) (rawLower l) rfl
  rw [rawH_bracket_lower] at h
  have hL : coupled Ω hΩ Γ g a - E i • a.1 =
      (-Ω l) • a.1 + (-g l) • spinZ (u i : Fock L) := by
    apply lp.ext
    funext q
    change (coupled Ω hΩ Γ g a - E i • a.1 : Fock L) q =
      (-Ω l)*(rawLower l (u i).1 q)+(-g l)*(spinSign q*(u i).1 q)
    exact congrFun h.symm q
  have hC := inner_comm_shift Ω hΩ Γ g (E i) (E j) a (u j) (hE j)
  rw [hu j,hL,inner_add_left,inner_smul_left,inner_smul_left,RCLike.conj_to_real,
    RCLike.conj_to_real,ha] at hC
  linarith

/-- Uniform in the other modes and all occupation numbers. The oscillator
energy denominator is bounded below by its own positive frequency. -/
theorem original_ground_lower_norm (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j)
    (l : L) : ‖destroyOn Ω hΩ l (u i)‖ ≤ |g l|/Ω l := by
  let d := destroyOn Ω hΩ l (u i)
  let z := spinZ (u i : Fock L)
  let W (j : I) : ℝ := ⟪d,b j⟫_ℝ
  let Z (j : I) : ℝ := ⟪z,b j⟫_ℝ
  have hpos : 0≤|g l|/Ω l := div_nonneg (abs_nonneg _) (hΩ l).le
  have hmW (j : I) : |W j| ≤ (|g l|/Ω l)*|Z j| := by
    have hp : 0 < Ω l+(E j-E i) := add_pos_of_pos_of_nonneg (hΩ l) (sub_nonneg.mpr (hm j))
    have hh := congrArg (fun r : ℝ => |r|) (original_ground_lower_row Ω hΩ Γ g b E u hu he i j l)
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos hp] at hh
    change (Ω l+(E j-E i))*|W j| = |g l| * |Z j| at hh
    have hle : Ω l*|W j| ≤ |g l| * |Z j| :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sub_nonneg.mpr (hm j))) (abs_nonneg _)).trans hh.le
    calc
      _ ≤ (|g l| * |Z j|)/Ω l := (le_div_iff₀ (hΩ l)).mpr (by rw [mul_comm]; exact hle)
      _ = _ := by ring
  have hdterm (j : I) : ⟪d,b j⟫_ℝ*⟪b j,d⟫_ℝ=(W j)^2 := by
    rw [real_inner_comm d (b j),pow_two]
  have hzterm (j : I) : ⟪z,b j⟫_ℝ*⟪b j,z⟫_ℝ=(Z j)^2 := by
    rw [real_inner_comm z (b j),pow_two]
  have hd := b.summable_inner_mul_inner d d
  have hz := b.summable_inner_mul_inner z z
  have hdt := b.tsum_inner_mul_inner d d
  have hzt := b.tsum_inner_mul_inner z z
  simp_rw [hdterm] at hd hdt
  simp_rw [hzterm] at hz hzt
  have hmP (j : I) : (W j)^2≤(|g l|/Ω l)^2*(Z j)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hmW j) 2
    simpa only [mul_pow,sq_abs] using h
  have hcmp := Summable.tsum_le_tsum hmP hd (hz.mul_left ((|g l|/Ω l)^2))
  rw [tsum_mul_left,hdt,hzt,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hcmp
  have hnz : ‖z‖≤1 := by
    dsimp only [z]
    refine (spinZ_norm_le _).trans_eq ?_
    rw [hu i,b.orthonormal.norm_eq_one]
  have hnz2 : ‖z‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg z) hnz 2
  exact (sq_le_sq₀ (norm_nonneg d) hpos).mp
    (hcmp.trans (mul_le_of_le_one_right (sq_nonneg _) hnz2))

/-- Field expectation of the exact original ground state, independent of
ring/KMS path identifications or a uniform oscillator occupation cutoff. -/
theorem original_ground_ZB_abs_cap (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) :
    |⟪spinZ (u i : Fock L),wardBathField Ω hΩ g (u i)⟫_ℝ| ≤
      2*∑ l, (g l)^2/Ω l := by
  let v : Fock L := u i
  have hn : ‖spinZ v‖≤1 := (spinZ_norm_le v).trans_eq (by
    change ‖(u i : Fock L)‖=1
    rw [hu i,b.orthonormal.norm_eq_one])
  have hmode (l : L) : ⟪spinZ v,createOn Ω hΩ l (u i)+destroyOn Ω hΩ l (u i)⟫_ℝ =
      2*⟪spinZ v,destroyOn Ω hΩ l (u i)⟫_ℝ := by
    change _=2*⟪spinZ (u i : Fock L),destroyOn Ω hΩ l (u i)⟫_ℝ
    rw [spinZ_symmetric (u i : Fock L) (createOn Ω hΩ l (u i)+destroyOn Ω hΩ l (u i))]
    exact spinZ_coordinate_form Ω hΩ l (u i)
  change |⟪spinZ v,wardBathField Ω hΩ g (u i)⟫_ℝ| ≤ _
  unfold wardBathField
  rw [inner_sum]
  simp_rw [inner_smul_right,hmode]
  calc
    _ ≤ ∑ l, |g l*(2*⟪spinZ v,destroyOn Ω hΩ l (u i)⟫_ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, 2*((g l)^2/Ω l) := by
      apply Finset.sum_le_sum
      intro l _
      have hnorm := (abs_real_inner_le_norm (spinZ v) (destroyOn Ω hΩ l (u i))).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)
      have hb := hnorm.trans (original_ground_lower_norm Ω hΩ Γ g b E u hu he i hm l)
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      calc
        _ ≤ |g l| * (2*(|g l|/Ω l)) := by gcongr
        _ = _ := by rw [←sq_abs (g l)]; ring
    _ = _ := (Finset.mul_sum ..).symm

end SKFock

#print axioms SKFock.original_ground_lower_row
#print axioms SKFock.original_ground_lower_norm
#print axioms SKFock.original_ground_ZB_abs_cap
