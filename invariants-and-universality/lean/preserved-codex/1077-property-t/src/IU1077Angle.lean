import IU1077LinkBounds
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : E →* V ≃ₗᵢ[ℝ] V)

theorem pair_bound (c d : E) (hd : d^7 = 1) (hcd : Commute c d)
    (u w : V) (hu : ρ c u = u) (hw : ρ d w = w) :
    let v := u-w
    7 * ‖v‖^2 ≤ 7 * ⟪ρ c v,v⟫ + 2 * ⟪total ρ (cyc d 7) v,v⟫ := by
  intro v
  let z := v - ρ c v
  have hz : ρ d z = z := by
    unfold z v
    rw [map_sub (ρ c),hu,sub_sub_sub_cancel_left,map_sub,← act_mul,← hcd.eq,act_mul,hw]
  have h1 := cyc_orth ρ hz 7 v
  have h2 := cyc_sq ρ hd v
  have h3 : ‖z‖^2 = 2 * (‖v‖^2 - ⟪ρ c v,v⟫) := by
    rw [show z = _ from rfl,norm_sub_sq_real,LinearIsometryEquiv.norm_map,real_inner_comm]
    ring
  have h4 : ⟪v,z⟫ = ‖v‖^2 - ⟪ρ c v,v⟫ := by
    rw [show z = _ from rfl,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm]
  have h5 := sq_nonneg ‖(2:ℝ) • total ρ (cyc d 7) v - (7:ℝ) • z‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    Real.norm_of_nonneg (show (0:ℝ) ≤ 7 by norm_num)] at h5
  norm_num at h1 h2
  linarith

theorem list_bound (l : List Coord) (k : List ℕ) (hl : l.length = k.length)
    (h7 : ∀ d ∈ l, b d ^ 7 = 1)
    (hcomm : ∀ p ∈ l.zip k, Commute (b p.1) (a p.2))
    (u w : V) (hu : Ax ρ u) (hw : Bx ρ w) :
    let v := u-w
    (l.length:ℝ) * 7 * ‖v‖^2 ≤ 7 * ⟪total ρ (k.map a) v,v⟫ +
       2 * ⟪total ρ (l.flatMap fun i => cyc (b i) 7) v,v⟫ := by
  intro v
  induction l generalizing k with
  | nil =>
    have e : k = [] := List.length_eq_zero_iff.mp hl.symm
    simp [e,total]
  | cons i l ih =>
    cases k with
    | nil => simp at hl
    | cons j k =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.zip_cons_cons,List.forall_mem_cons] at hcomm
      simp only [List.forall_mem_cons] at h7
      specialize ih k hl h7.2 hcomm.2
      have hh : ρ (a j) u = u := by rw [a,act_mul,fixed_pow ρ hu.1,hu.2]
      have hp := pair_bound ρ (a j) (b i) h7.1 hcomm.1.symm u w hh (all_b ρ hw i)
      have he : total ρ ((j::k).map a) v = ρ (a j) v + total ρ (k.map a) v := by
        simp [total]
      rw [List.flatMap_cons,total_append,he,inner_add_left,inner_add_left,
        List.length_cons,Nat.cast_succ]
      dsimp only [v] at *
      linarith

theorem angle (u w : V) (hu : Ax ρ u) (hw : Bx ρ w)
    (h : ∀ q, Ax ρ q → ⟪u-w,q⟫ = 0) :
    2 * ‖u-w‖^2 ≤ 63 * ‖avg ρ Bwords (u-w)‖^2 := by
  have hh := list_bound ρ lines refls rfl line7 mixed u w hu hw
  dsimp only at hh
  rw [← S_line,show lines.length = 9 from rfl] at hh
  change (↑(9:ℕ):ℝ)*7*‖u-w‖^2 ≤ 7*⟪total ρ Twords (u-w),u-w⟫ +
    2*⟪total ρ Swords (u-w),u-w⟫ at hh
  norm_num at hh
  linarith [T_bound ρ (u-w) h,S_bound ρ (u-w)]

end
end IU1077.Cap
