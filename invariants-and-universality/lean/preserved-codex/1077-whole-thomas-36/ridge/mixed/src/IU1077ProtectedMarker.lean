import IU1077MarkedKernel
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
variable {δ m : ℕ} {t : L.Q} (A : Marking (metric L) δ m t)
include A in
theorem keeps_marked (hh : (metric L).FourPoint δ) {R : ℕ}
    (l : 50000*(R+R+1) ≤ m) : keeps L (L.add {t}) (seedWords.ball R) := by
  intro x hx y hy he
  have hm : (L.add {t}).π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  have z : L.π (x⁻¹*y) ∈ normalClosure ({t} : Set L.Q) :=
    (QuotientGroup.eq_one_iff (N := (L.add {t}).N) _).mp hm
  have p := projection_length L (seedWords.ball_mul (seedWords.ball_inv hx) hy)
  by_contra bad
  have ne : L.π (x⁻¹*y) ≠ 1 := by rw [map_mul,map_inv,Ne,inv_mul_eq_one]; exact bad
  exact (A.marked_systole hh l z ne).not_ge p

theorem letter_identified (s : Letter) (a : Seed) :
    (identify L s a).π s.val = (identify L s a).π a := by
  let T : Set L.Q := {L.π s.val * (L.π a)⁻¹}
  have e : L.next T (L.π s.val * (L.π a)⁻¹) = 1 := L.kills (Set.mem_singleton _)
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  exact e

include h in
theorem protected_letter {H : Subgroup Seed} (inf : Infinite (H.map L.π))
    (nc : ¬ IsCyclic (H.map L.π)) (s : Letter) (R : ℕ) :
    ∃ a ∈ H, let M := identify L s a
      M.π s.val = M.π a ∧ keeps L M (seedWords.ball R) ∧ Kazhdan M.Q ∧
      (Listed L → Listed M) := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨a,u,ha,eq,⟨A⟩⟩ := forcing_word h inf nc s hh (show 3 ≤ 50000*(R+R+1) by omega)
  refine ⟨a,ha,letter_identified s a,?_,stage_property _,fun l => add_finite l _ (Set.finite_singleton _)⟩
  rw [eq]
  exact keeps_marked A hh le_rfl

end
end IU1077.Cap.Filling
