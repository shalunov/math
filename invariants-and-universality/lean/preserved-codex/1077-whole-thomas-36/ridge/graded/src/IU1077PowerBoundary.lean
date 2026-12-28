import IU1077RankCancellation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

theorem power_segment (hp : Odd P.p.val) (u : Disk P.Label)
    (whole : ∀ c ∈ u, P.PureOne c.idx) (ne : boundary P.relator u ≠ 1) :
    ∃ a : Fin 2 × Bool, replicate (P.p.val / 2 + 1) a <:+: (boundary P.relator u).toWord := by
  obtain ⟨v,s,m⟩ := lift_shortest P.relator u
  have p := (slide_support P.relator s P.PureOne).mp whole
  have pos : ∀ c ∈ v, 0 < FreeGroup.norm (c.word P.relator) := by
    intro c hc
    obtain ⟨_,_,_,_,_,h⟩ := P.pure_one_arm (p c hc)
    rw [arm_length h]
    have := P.p.property.pos
    omega
  have bd := (slide_invariants P.relator P.rank s).1
  by_cases h : Rises P.relator v
  · rw [bd] at ne ⊢
    cases v with
    | nil => exact (ne rfl).elim
    | cons a t =>
      obtain ⟨c,ca,ct,k⟩ := rises_head P.relator pos h
      obtain ⟨j,b,w,_,_,q⟩ := P.pure_one_arm (p a mem_cons_self)
      rw [arm_length q] at k
      rw [q.2.2] at ca
      have le : P.p.val/2+1 ≤ P.p.val := by have := P.p.property.pos; omega
      have f := prefix_of_prefix_length_le (start_block le) ca
        (by rw [length_append,length_replicate]; omega)
      obtain ⟨r,e⟩ := f.trans ct
      exact ⟨_,w,r,e⟩
  unfold Rises at h
  push Not at h
  obtain ⟨l,a,b,t,rfl,bot⟩ := h
  obtain ⟨f,_⟩ := P.opposed_drop (P.peak_opposed hp (p a (by simp)) (p b (by simp)) m
    (fun h => (bot h.1).not_gt h.2))
  have lis : ∀ c ∈ l++t, P.PureOne c.idx := by
    simp only [List.forall_mem_append,List.forall_mem_cons] at p ⊢
    exact ⟨p.1,p.2.2.2⟩
  rw [bd_append,bd_cons,bd_cons,← mul_assoc (a.word _),f,one_mul,← bd_append] at bd
  have lower : (l++t).length < u.length := by rw [slide_length P.relator s]; simp
  rw [bd] at ne ⊢
  exact power_segment hp (l++t) lis ne
termination_by u.length
decreasing_by exact lower

end
end IU1077.Graded.Parameters
