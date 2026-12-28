import IU1077RankPeak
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

theorem pure_one_pair {u : Disk P.Label} (hp : Odd P.p.val)
    (whole : ∀ c ∈ u, P.PureOne c.idx) (ne : u ≠ []) (e : boundary P.relator u = 1) :
    ∃ l a b t, Slides P.relator u (l ++ a::b::t) ∧ P.Opposed a b := by
  obtain ⟨v,s,m⟩ := lift_shortest P.relator u
  have p := (slide_support P.relator s P.PureOne).mp whole
  have nz : v ≠ [] := by
    intro h
    exact ne (length_eq_zero_iff.mp ((slide_length P.relator s).trans (h ▸ rfl)))
  have pos : ∀ c ∈ v, 0 < FreeGroup.norm (c.word P.relator) := by
    intro c hc
    obtain ⟨_,_,_,_,_,h⟩ := P.pure_one_arm (p c hc)
    rw [arm_length h]
    have := P.p.property.pos
    omega
  have cl := (slide_invariants P.relator P.rank s).1.symm.trans e
  obtain ⟨l,a,b,t,rfl,bad⟩ := sphere_peak P.relator nz pos cl
  exact ⟨_,_,_,_,s,P.peak_opposed hp (p a (by simp)) (p b (by simp)) m bad⟩

/-- Genuine cancellation on the original labeled disks. There is no
bound on the number of cells, conjugator lengths, or slides. -/
theorem pure_one_sphere {u : Disk P.Label} (hp : Odd P.p.val)
    (whole : ∀ c ∈ u, P.PureOne c.idx) (ne : u ≠ []) (e : boundary P.relator u = 1) :
    GradedPair P.relator P.rank u := by
  obtain ⟨l,⟨i,s,x⟩,⟨j,t,y⟩,v,h,k⟩ := P.pure_one_pair hp whole ne e
  obtain ⟨rfl,rfl,z⟩ : i = j ∧ (!s) = t ∧ Commute (x⁻¹*y) (P.relator i) := k
  exact ⟨l,v,i,s,x,y,x⁻¹*y,h,z,by rw [mul_inv_cancel]; exact one_mem _⟩

theorem opposed_drop {a b : Cell P.Label} (h : P.Opposed a b) :
    a.word P.relator * b.word P.relator = 1 ∧ a.count + b.count = 0 := by
  obtain ⟨i,s,x⟩ := a
  obtain ⟨j,t,y⟩ := b
  obtain ⟨rfl,rfl,c⟩ : i = j ∧ (!s) = t ∧ Commute (x⁻¹*y) (P.relator i) := h
  have q := shift_path P.relator c (!s) x
  rw [mul_inv_cancel_left] at q
  refine ⟨?_,?_⟩
  · rw [q]
    cases s <;> simp [Cell.word,mul_assoc]
  cases s <;> simp [Cell.count]

end
end IU1077.Graded.Parameters
