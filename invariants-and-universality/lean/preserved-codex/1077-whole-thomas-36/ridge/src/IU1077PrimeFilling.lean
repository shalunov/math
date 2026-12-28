import IU1077StageICC
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem projected_next (L : Stage) (R : Set L.Q) :
    (metric L).Projects (metric (L.add R)) (L.next R) := by
  intro k
  rw [metric,metric,Alphabet.project_ball,Alphabet.project_ball,image_image]
  rfl

variable {u v : Seed} (e : ¬ IsOfFinOrder (origin.π u))
    (a : zpowers (origin.π v) = axisGroup (origin.π u))
include e a

theorem seed_axes :
    ∃ N : ℕ, ∀ p, N < p → Nat.Prime p →
      PrimeAxes (origin.odd u v p) p ∧ ∃ δ, (metric (origin.odd u v p)).FourPoint δ := by
  obtain ⟨δ,hh⟩ := initial.hyperbolic
  let W := metric origin
  let w := origin.π v
  obtain ⟨C,line⟩ := W.linear_axis hh (primitive_regular e a)
  obtain ⟨N,c⟩ := eventually_central initial e a hh line
  let m := 2*(100*W.span w C δ + 100*W.span w C δ)*W.width δ
  refine ⟨N + depth W w C δ + m,?_⟩
  intro p l hp
  let f := origin.next (origin.powerWords u v p)
  have he : f.ker = normalClosure ({w^p} : Set origin.Q) := by
    unfold f
    rw [Level.next_ker,Level.powerWords,ite_eq_right e]
  have hf : Surjective f := origin.next_onto _
  have hc := c p (by omega) f hf he
  refine ⟨?_,power_hyperbolic initial e a hh line f _ (projected_next origin (origin.powerWords u v p)) he
    (show m < p by omega)⟩
  intro y ne fy
  have tw : (f w)^p = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,he]
    exact subset_normalClosure rfl
  refine filled_axes (L := origin.odd u v p) hp tw hc ?_ ne
  obtain ⟨x,cx,tx⟩ := lift_torsion initial e a hh line f
    (show depth W w C δ < p by omega) hf he fy
  refine ⟨f x,?_,cx⟩
  rcases tx with ft|m
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective origin.N x
    have t : IsOfFinOrder g := by
      obtain ⟨n,hn,o⟩ := isOfFinOrder_iff_pow_eq_one.mp ft
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact ⟨n,hn,origin_inj (by rw [map_pow,map_one]; exact o)⟩
    rw [Development.Straight.no_torsion _ t,map_one,map_one]
    exact one_mem _
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp m
  rw [map_zpow]
  exact zpow_mem (mem_zpowers _) _

end
end IU1077.Cap.Filling
