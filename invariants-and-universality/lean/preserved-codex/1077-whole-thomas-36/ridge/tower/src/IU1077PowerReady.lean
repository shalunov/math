import IU1077PowerTorsion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {u v : Seed} (e : ¬ IsOfFinOrder (L.π u))
    (a : zpowers (L.π v) = axisGroup (L.π u))
include h e a
theorem power_ready :
    ∃ N : ℕ, ∀ p, N < p → Nat.Prime p → Odd p →
      let M := L.odd u v p
      Eligible M ∧ PrimeTorsion M ∧ orderOf (M.π u) = p := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  let W := metric L
  let w := L.π v
  obtain ⟨C,line⟩ := W.linear_axis hh (primitive_regular e a)
  obtain ⟨N,c⟩ := eventual_torsion h e a hh line
  let m := 2*(100*W.span w C δ + 100*W.span w C δ)*W.width δ
  obtain ⟨t,Z,b⟩ := infinite_fills h e a
  obtain ⟨Q,q⟩ := eventual_prime h e a 0
  refine ⟨N+m+Z+Q,?_⟩
  intro p l hp op
  let f := L.next (L.powerWords u v p)
  let M := L.odd u v p
  have he : f.ker = normalClosure ({w^p} : Set L.Q) := by
    unfold f
    rw [Level.next_ker,Level.powerWords,ite_eq_right e]
  have hf : Surjective f := L.next_onto _
  obtain ⟨nt,inf⟩ := b p (by omega)
  obtain ⟨_,o⟩ := q p (by omega) hp
  have nu : M.π u ≠ 1 := fun k => hp.ne_one (o.symm.trans (orderOf_eq_one_iff.mpr k))
  have fu : IsOfFinOrder (M.π u) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,hp.pos,by rw [← o]; exact pow_orderOf_eq_one _⟩
  have ow : orderOf (f w) = p := by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    apply orderOf_eq_prime
    · rw [← map_pow,← MonoidHom.mem_ker,he]
      exact subset_normalClosure rfl
    have root : L.π u ∈ zpowers w := by unfold w; rw [a]; exact (along _).property
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp root
    intro z
    apply nu
    change f (L.π u) = 1
    rw [← hi,map_zpow,z,one_zpow]
  have ax := c p (by omega) hp op M f hf he ow
  obtain ⟨k,kh⟩ := power_hyperbolic h e a hh line f (metric M)
    (projected_next L (L.powerWords u v p)) he (show m < p by omega)
  exact ⟨⟨inf,mixed_classes ax kh nu fu nt,⟨k,kh⟩,mixed_finite ax,
    fun x nx fx => ⟨(ax x nx fx).odd,fun _ k => mixed_commute ax nx fx k⟩⟩,ax,o⟩

end
end IU1077.Cap.Filling
