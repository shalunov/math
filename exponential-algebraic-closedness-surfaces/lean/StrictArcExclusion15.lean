module
public import StrictArcFields15
public import StrictIntegerSliceRows15
public import StrictGenericPrincipal15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Mero
variable {d : ℕ} {W : Set (Point (d+2))} {H : Submodule ℂ (Vec (d+2))} {w : Point (d+2)}

/-- Actual analytic Ax exclusion on a translate of the genuine additive
tangent: *every* holomorphic complex arc through w in the corresponding
logarithmic slice is locally constant. Includes all possible postselected
integer relations, even when none are constant. -/
theorem logarithmic_slice_arc_constant (upper : SliceUpperAt W H w) (wt : Torus w.2)
    (x : ℂ → Vec (d+2)) (an : ∀ j, AnalyticAt ℂ (fun t => x t j) 0)
    (plane : ∀ᶠ t in 𝓝 (0:ℂ), x t-x 0 ∈ H)
    (inW : ∀ᶠ t in 𝓝 (0:ℂ), Mero.moved w (x 0) (x t) ∈ W) :
    x =ᶠ[𝓝 (0:ℂ)] (fun _ => x 0) := by
  classical
  let u (j : Fin (d+2)) := Mero.germ (fun t => x t j) (an j).meromorphicAt
  let y (t : ℂ) := Mero.moved w (x 0) (x t)
  let v (j : Fin (d+2)) := Mero.germ (fun t => (y t).2 j) (Mero.moved_analytic w (x 0) x an j).meromorphicAt
  let g (j : Fin (d+2)) := Mero.D (u j)
  by_cases zero : g = 0
  · apply (eventually_all.mpr (fun j => Mero.constant_of_deriv_germ (an j) (congrFun zero j))).mono
    exact fun _ h => funext h
  obtain ⟨k,proper,A,ai,rows,b,ind⟩ := independent_rows_and_coordinates g zero
  let μ := 𝓝[≠] (0:ℂ)
  have levels : ∀ᶠ t in μ, addMap A (x t) = addMap A (x 0) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_all.mpr
      (fun j => Mero.constant_row x an (A j) (rows j)))] with t ht
    exact funext ht
  have adeal (P : MvPolynomial (Fin (d+2)) ℂ) (hk : ∀ᶠ t in μ, eval (x t) P = 0) :
      aeval u P = 0 := by
    apply Subtype.ext
    exact (Mero.eval_rep (fun j t => x t j) (fun j => (an j).meromorphicAt) P).trans (Mero.eq_germ.mpr hk)
  have mdeal : torusGermIdeal μ y ≤ RingHom.ker (aeval v).toRingHom := by
    intro P hP
    change aeval v P = 0
    apply Subtype.ext
    exact (Mero.eval_rep (fun j t => (y t).2 j)
      (fun j => (Mero.moved_analytic w (x 0) x an j).meromorphicAt) P).trans
      (Mero.eq_germ.mpr ((mem_torusGermIdeal μ y P).mp hP))
  have up := upper k A proper ai ℂ μ x y (x 0) ((plane.filter_mono nhdsWithin_le_nhds).and levels)
    ((inW.filter_mono nhdsWithin_le_nhds).and (levels.mono fun t level => Mero.moved_character w _ _ A level))
    M u v adeal mdeal
  have vn (i) : v i ≠ 0 := by
    intro eq
    have he : ∀ᶠ t in μ, (y t).2 i = 0 := Mero.eq_germ.mp (congrArg Subtype.val eq)
    obtain ⟨t,ht⟩ := he.exists
    exact mul_ne_zero (wt i) (Complex.exp_ne_zero _) ht
  have lin (a : Row (d+2-k)) (eq : Mero.D (∑ j, (a j : M) * u (b j)) = 0) : a = 0 := by
    apply _root_.funext
    apply Fintype.linearIndependent_iff.mp ind a
    simpa only [← zsmul_eq_mul,map_sum,map_zsmul,Function.comp_apply,g] using eq
  let j : Fin (d+2-k) := ⟨0,by omega⟩
  have ac : Mero.D (u (b j)) ≠ 0 := ind.ne_zero j
  obtain ⟨t,indep⟩ := Mero.field_ax (h := 0) (u ∘ b) (v ∘ b) (fun i => vn (b i))
    (fun i => Mero.moved_log w _ x an (b i)) lin j ac
  let a (j : Fin ((d+2-k)+1)) : Coord (d+2) := Sum.map b b (t j)
  have e (j) : Sum.elim u v (a j) = Sum.elim (u ∘ b) (v ∘ b) (t j) := by
    unfold a; cases t j <;> rfl
  have selected : AlgebraicIndependent ℂ (fun j => Sum.elim u v (a j)) := by
    simp_rw [e]; exact indep
  exact (one_ne_zero (no_positive_slice (h := 1) up a selected)).elim

end EAC.ResultI.StrictCone
end
