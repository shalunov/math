import IU1077AxisIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem inf_zpower {x : L.Q} (hx : ¬ IsOfFinOrder x) {k : ℤ} (hk : k ≠ 0) :
    ¬ IsOfFinOrder (x^k) := by
  intro ht
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_zpow_eq_one.mp ht
  exact hx (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k*m,mul_ne_zero hk hm,by rw [zpow_mul,he]⟩)

theorem inf_member {x y : L.Q} (hx : ¬ IsOfFinOrder x) (hy : y ∈ zpowers x) (hn : y ≠ 1) :
    ¬ IsOfFinOrder y := by
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hy
  exact inf_zpower hx (fun e => hn (by rw [e,zpow_zero]))

theorem primitive_regular {g w : L.Q} (hg : ¬ IsOfFinOrder g)
    (e : zpowers w = axisGroup g) : ¬ IsOfFinOrder w := by
  have hi : g ∈ zpowers w := by rw [e]; exact (along g).property
  exact fun hf => hg (hf.of_mem_zpowers hi)

include h

theorem axis_cyclic {g : L.Q} (hg : ¬ IsOfFinOrder g) : IsCyclic (axisGroup g) := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  have := along_infinite hg
  have := (metric L).axis_index hh hg
  exact elementary_cyclic h _ (along g)

theorem primitive {g : L.Q} (hg : ¬ IsOfFinOrder g) :
    ∃ w : L.Q, zpowers w = axisGroup g ∧ ¬ IsOfFinOrder w ∧
      ∃ k : ℤ, k ≠ 0 ∧ g = w^k := by
  obtain ⟨w,e⟩ := (axisGroup g).isCyclic_iff_exists_zpowers_eq_top.mp (axis_cyclic h hg)
  have hi : g ∈ zpowers w := by rw [e]; exact (along g).property
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hi
  refine ⟨w,e,primitive_regular hg e,k,?_,hk.symm⟩
  exact fun t => hg (by rw [← hk,t,zpow_zero]; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,pow_one _⟩)

theorem equal_axis {g w : L.Q} (hg : ¬ IsOfFinOrder g)
    (hw : w ∈ axisGroup g) (hn : w ≠ 1) : axisGroup w = axisGroup g := by
  have cyc := axis_cyclic h hg
  have cg := IsCyclic.isMulCommutative (α := axisGroup g)
  have le : axisGroup g ≤ axisGroup w := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (cg.is_comm.comm (⟨y,hy⟩ : axisGroup g) ⟨w,hw⟩))
  obtain ⟨a,ha,reg,_⟩ := primitive h hg
  have nw := inf_member reg (show w ∈ zpowers a from ha.symm ▸ hw) hn
  have := axis_cyclic h nw
  have cw := IsCyclic.isMulCommutative (α := axisGroup w)
  refine le_antisymm ?_ le
  intro y hy
  exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
    (cw.is_comm.comm (⟨y,hy⟩ : axisGroup w) ⟨g,le (along g).property⟩))

end
end IU1077.Cap.Filling
