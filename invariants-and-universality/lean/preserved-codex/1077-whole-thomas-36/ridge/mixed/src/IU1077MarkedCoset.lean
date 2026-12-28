import IU1077MarkedAxis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open Spin

include h
theorem marked_coset {H : Subgroup L.Q} (inf : Infinite H) (nc : ¬ IsCyclic H)
    (x : L.Q) {δ m : ℕ} (hh : (metric L).FourPoint δ) (hm : 3 ≤ m) :
    ∃ t : L.Q, t*x⁻¹ ∈ H ∧ Nonempty (Marking (metric L) δ m t) := by
  let W := metric L
  obtain ⟨g,hg,ng⟩ := W.infinite_member hh inf
  obtain ⟨w,eq,r,_⟩ := primitive h ng
  obtain ⟨C,line⟩ := W.linear_axis hh r
  have find (y : L.Q) : ∃ b, b*y⁻¹ ∈ H ∧ b ∉ axisGroup g := by
    by_contra! bad
    have y' := bad y (by rw [mul_inv_cancel]; exact one_mem _)
    have := axis_cyclic h ng
    apply nc
    apply Subgroup.isCyclic_of_le (H' := axisGroup g)
    intro b hb
    have j := bad (b*y) (by rw [mul_inv_cancel_right]; exact hb)
    simpa only [mul_inv_cancel_right] using mul_mem j (inv_mem y')
  obtain ⟨b,hb,bo⟩ := find 1
  rw [inv_one,mul_one] at hb
  obtain ⟨c,hc,co⟩ := find x
  let M := W.span w C δ + W.d 1 b + W.d 1 c + W.slack w C δ + W.d 1 g + 1 + δ
  let n := 2*(0+100*W.span w C δ)*W.width δ + 1
  have hn : 2*(0+100*W.span w C δ)*W.width δ < n := Nat.lt_succ_self _
  obtain ⟨t,tx,f,F⟩ := marked_choices h ng eq hh line hm hg hb hc bo co
    (Nat.le_add_right _ δ : W.span w C δ + W.d 1 b + W.d 1 c + W.slack w C δ + W.d 1 g + 1 ≤ M) n hn
  obtain ⟨a,l,u⟩ := marker_control h ng eq hh line n hn
  have k : W.slack w C δ ≤ M := by unfold M; omega
  exact ⟨t,tx,⟨M,spinning h ng eq hh line n 0 hn,f,by unfold M; omega,a,l,u,
    spin_shadows h ng eq hh line n 0 hn,F,fun i y z => (W.projection_bound hh line i y z).trans
    (Nat.add_le_add_left k _),fun _ _ _ _ => W.cross_mark hh line k⟩⟩

theorem forcing_word {H : Subgroup Seed} (inf : Infinite (H.map L.π)) (nc : ¬ IsCyclic (H.map L.π))
    (s : Letter) {δ m : ℕ} (hh : (metric L).FourPoint δ) (hm : 3 ≤ m) :
    ∃ (a : Seed) (t : L.Q), a ∈ H ∧ identify L s a = L.add {t} ∧
      Nonempty (Marking (metric L) δ m t) := by
  obtain ⟨t,⟨b,hb,e⟩,u⟩ := marked_coset h inf nc (L.π s.val) hh hm
  refine ⟨b⁻¹,t,inv_mem hb,?_,u⟩
  rw [identify,map_inv,inv_inv,e,← mul_assoc]
  apply stage_eq
  apply congrArg (Subgroup.comap L.π)
  apply le_antisymm
  · apply normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr
      (Subgroup.Normal.conj_mem (inferInstance : (normalClosure ({t} : Set L.Q)).Normal)
        _ (subset_normalClosure (Set.mem_singleton _)) _)
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  let N := normalClosure ({L.π s.val*t*(L.π s.val)⁻¹} : Set L.Q)
  have z : L.π s.val*t*(L.π s.val)⁻¹ ∈ N := subset_normalClosure (Set.mem_singleton _)
  have k := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ z (L.π s.val)⁻¹
  rwa [inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at k

end
end IU1077.Cap.Filling
