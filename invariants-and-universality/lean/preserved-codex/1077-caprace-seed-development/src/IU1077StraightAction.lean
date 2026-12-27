import IU1077StraightMoves
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray

abbrev Record := {s : Stack // Sound s}
def start : Record := ⟨.root,init⟩

def move (d : Ray) : Equiv.Perm Record where
  toFun s := ⟨advance s.val d,s.property.step _⟩
  invFun s := ⟨advance s.val (J d),s.property.step _⟩
  left_inv s := Subtype.ext (retrace s.property d)
  right_inv s := Subtype.ext (by simpa only [JJ] using retrace s.property (J d))

theorem face (g i) : move (bb i (tag i g)) * move (ab g) = move (ab (flip g i)) := by
  ext s : 1
  exact Subtype.ext (triangle s.property g i)

/-- Choose the even endpoint of each paired b-b edge as the
representative of its c vertex. -/
def half (g : E) (i : Slot) : Equiv.Perm Record :=
  if parity g then move (bb i (tag i g)) else 1

def cross : Edge → E → Equiv.Perm Record
  | .ab,g => move (ab g)
  | .bc i,g => half g i
  | .ac i,g => half g i * move (ab g)

theorem half_slide (g : E) (i : Slot) {u : E} (h : u ∈ B i) :
    half (g*u) i = half g i := by
  obtain ⟨j,hj⟩ := natural (by decide : 0 < 7)
    (line7 (vec i) (List.get_mem lines i)) h
  have hd : δ u = 1 := by rw [← hj]; simp [b,x,y,z,onD]
  have he : parity (g*u) = parity g := by unfold parity; rw [map_mul,hd,mul_one]
  rw [half,he,tag_shift h,half]

theorem paired_slide (g : E) (i : Slot) :
    cross (.ac i) (flip g i) = cross (.ac i) g := by
  cases h : parity g
  · simpa [cross,half,h] using face (flip g i) i
  simpa [cross,half,h] using (face g i).symm

theorem cross_slide (e : Edge) (g : E) (u : e.K) : cross e (g*u.val) = cross e g := by
  cases e with
  | ab =>
    have h : u.val = 1 := mem_bot.mp u.property
    rw [h,mul_one]
  | bc i => exact half_slide g i u.property
  | ac i =>
    by_cases hn : u.val = 1
    · rw [hn,mul_one]
    rw [a_nonzero (i := i) u.property hn]
    exact paired_slide _ _

open Route
def walk : {u v : V} → Route u v → E → Equiv.Perm Record
  | _,_,.stay _,_ | _,_,.change _ _,_ => 1
  | _,_,.go e,g => cross e g
  | _,_,.back e,g => (cross e g)⁻¹
  | _,_,.join p q,g => walk q (g * weight p) * walk p g

theorem invariant {u v} {p q : Route u v} (h : Hom p q) (g : E) :
    walk p g = walk q g := by
  induction h generalizing g with
  | refl | identity => rfl
  | symm _ ih => exact (ih g).symm
  | trans _ _ ih ik => exact (ih g).trans (ik g)
  | comp hp _ ih ik => simp only [walk,hp.weight_eq,ih,ik]
  | assoc => simp only [walk,weight,mul_assoc]
  | left | right | product | out | ret => simp [walk,weight]
  | triangle => simp [walk,weight,cross]
  | slide e u =>
    change cross e (g*u.val) * 1 = 1 * cross e g
    rw [mul_one,one_mul,cross_slide]

theorem read_eq {u v} {p q : Route u v} (h : weight p = weight q) :
    walk p 1 start = walk q 1 start := by rw [invariant (equivalence.mpr h)]

end Straight

end
end IU1077.Cap.Development
