import IU1077StackDepth
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray Route

theorem half_measured {s : Record} (h : Measured s) (g i) :
    Measured (half g i s) ∧ Measured ((half g i)⁻¹ s) := by
  unfold half
  split
  · exact ⟨h.move _,h.move (J _)⟩
  rw [inv_one]; exact ⟨h,h⟩

theorem cross_measured {s : Record} (h : Measured s) (g e) :
    Measured (cross e g s) ∧ Measured ((cross e g)⁻¹ s) := by
  cases e with
  | ab => exact ⟨h.move _,h.move (ba g)⟩
  | bc i => exact half_measured h g i
  | ac i =>
    rw [cross,mul_inv_rev]
    exact ⟨(half_measured (h.move (ab g)) g i).1,((half_measured h g i).2).move (ba g)⟩

theorem walk_measured {s : Record} (h : Measured s) {u v} (p : Route u v) (g) :
    Measured (walk p g s) := by
  induction p generalizing g s with
  | stay | change => exact h
  | go e => exact (cross_measured h g e).1
  | back e => exact (cross_measured h g e).2
  | join p q ih ik => exact ik (ih h g) (g*weight p)

def atV (v : V) (g : E) := walk (realize_weight .a v g).choose 1 start
abbrev atA := atV .a
abbrev atB := atV .b
abbrev ha (g : E) := height (atA g)
abbrev hb (g : E) := height (atB g)

theorem measured (v g) : Measured (atV v g) :=
  walk_measured (s := start) ⟨_,.zero⟩ _ 1

theorem at_join {v u} (p : Route v u) (g : E) :
    atV u (g * weight p) = walk p g (atV v g) := by
  obtain ⟨q,hq⟩ := realize_weight .a v g
  have he := read_eq (q := q ⬝ p)
    ((realize_weight .a u (g*weight p)).choose_spec.trans (by rw [weight,hq]))
  rw [walk,one_mul,hq,Equiv.Perm.mul_apply] at he
  have hh : atV v g = walk q 1 start :=
    read_eq ((realize_weight .a v g).choose_spec.trans hq.symm)
  rw [hh]; exact he

theorem at_shift {v : V} (g : E) {u : E} (h : u ∈ v.K) : atV v (g*u) = atV v g :=
  at_join (change v ⟨u,h⟩) g

theorem same_a (g i) : atA (flip g i) = atA g :=
  at_shift (v := .a) _ ⟨_,a_fixed i⟩

theorem same_b {g h : E} {i} (he : tag i g = tag i h) : atB g = atB h := by
  have hu : g⁻¹*h ∈ V.b.K := (Edge.bc i).lo (QuotientGroup.eq.mp he)
  simpa only [mul_inv_cancel_left] using (at_shift (v := .b) g hu).symm

theorem toB (g : E) : move (ab g) (atA g) = atB g := by
  have h := at_join (go .ab) g
  rw [weight,mul_one] at h; exact h.symm

theorem toA (g : E) : move (ba g) (atB g) = atA g := by
  have h := at_join (back .ab) g
  rw [weight,mul_one] at h; exact h.symm

theorem toOther (g : E) (i : Slot) :
    move (bb i (tag i g)) (atB g) = atB (flip g i) := by
  rw [← toB g,← Equiv.Perm.mul_apply,face,← same_a g i,toB]

theorem common_max {s : Record} {d e t : Ray} (h : Measured s) (a : Adj d e) (b : Adj d t)
    (hd : height (move d s) ≤ height s)
    (he : height (move e s) ≤ height (move d s))
    (ht : height (move t s) ≤ height (move d s)) : e = t :=
  common s.property.clique (min_neighbor h a hd he) (min_neighbor h b hd ht) a.symm b.symm

end Straight

end
end IU1077.Cap.Development
