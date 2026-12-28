import IU1077CentralRange
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {δ : ℕ} (hh : (metric L).FourPoint δ)
include hh
theorem nonabelian_classes (o : PrimeTorsion L) {v a b : L.Q} (nv : ¬ IsOfFinOrder v)
    (ne : ¬ Commute a b) : icc L.Q := by
  by_cases free : ∀ x : L.Q, IsOfFinOrder x → x = 1
  · intro x nx c
    have ax : a ≠ 1 := fun e => ne (e.symm ▸ Commute.one_left b)
    have bx : b ≠ 1 := fun e => ne (e.symm ▸ Commute.one_right a)
    have ix : ¬ IsOfFinOrder x := fun f => nx (free _ f)
    obtain ⟨i,ni,ai⟩ := common_power hh ix c (show ¬ IsOfFinOrder a from fun f => ax (free _ f))
    obtain ⟨j,nj,bj⟩ := common_power hh ix c (show ¬ IsOfFinOrder b from fun f => bx (free _ f))
    let H := axisGroup (x^(i*j))
    have : IsCyclic H := central_transfer hh free (inf_zpower ix (mul_ne_zero ni nj))
    have ha : a ∈ H := mem_centralizer_singleton_iff.mpr (by
      rw [zpow_mul]; exact ai.zpow_right j)
    have hb : b ∈ H := mem_centralizer_singleton_iff.mpr (by
      rw [mul_comm i j,zpow_mul]; exact bj.zpow_right i)
    exact ne (congrArg Subtype.val ((IsCyclic.isMulCommutative (α := H)).is_comm.comm
      ⟨a,ha⟩ ⟨b,hb⟩))
  push Not at free
  obtain ⟨u,f,n⟩ := free
  exact mixed_classes o hh n f nv

end
end IU1077.Cap.Filling
