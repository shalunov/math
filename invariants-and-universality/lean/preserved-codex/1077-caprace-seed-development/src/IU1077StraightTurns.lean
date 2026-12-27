import IU1077ChartComparison
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

/- Pair the two triangles at each ac-panel. The extra edge between
the b vertices through c has a direction for each B-coset and slot. -/
inductive Ray
  | ab (g : E)
  | ba (g : E)
  | bb (i : Slot) (c : E ⧸ B i)

open Ray

def flip (g : E) (i : Slot) := g * a (refl i)

@[simp] theorem twice (g i) : flip (flip g i) i = g := by
  rw [flip,flip,mul_assoc,← sq,a_sq,mul_one]

theorem flip_inj {g i j} (h : flip g i = flip g j) : i = j := by
  have he := congrArg δ (mul_left_cancel h : a (refl i) = a (refl j))
  rw [a_coords,a_coords] at he
  by_contra hn
  exact (offsets i j hn).1 (sub_eq_zero.mpr (DihedralGroup.sr.inj he).symm)

abbrev tag (i : Slot) (g : E) : E ⧸ B i := QuotientGroup.mk g

theorem tag_shift {i u} (hu : u ∈ B i) (g : E) : tag i (g*u) = tag i g := by
  symm
  exact QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])

theorem flip_tag {i g h} (he : tag i g = tag i h) :
    tag i (flip g i) = tag i (flip h i) := by
  have hu := QuotientGroup.eq.mp he
  obtain ⟨n,hn⟩ := natural (by decide : 0 < 7)
    (line7 (vec i) (List.get_mem lines i)) hu
  have hc : Commute (b (vec i)) (a (refl i)) := mixed (vec i,refl i) (paired i)
  have he' : Commute (g⁻¹*h) (a (refl i)) := hn ▸ hc.pow_left n
  have hh : flip h i = flip g i * (g⁻¹*h) := by
    rw [flip,flip,mul_assoc,← he'.eq,← mul_assoc,mul_inv_cancel_left]
  rw [hh,tag_shift hu]

def J : Ray → Ray
  | ab g => ba g
  | ba g => ab g
  | bb i c => bb i (tag i (flip c.out i))

@[simp] theorem Jbb (i g) : J (bb i (tag i g)) = bb i (tag i (flip g i)) :=
  congrArg (bb i) (flip_tag (Quotient.out_eq _))

@[simp] theorem JJ (d) : J (J d) = d := by
  cases d with
  | ab | ba => rfl
  | bb i c =>
    induction c using Quotient.inductionOn with
    | _ g => change J (J (bb i (tag i g))) = bb i (tag i g); simp

/-- The third direction goes from the tip of the first to the tip
of the second. These are the three based turns of a paired face. -/
inductive Turn : Ray → Ray → Ray → Prop
  | aa (g i) : Turn (ab g) (ab (flip g i)) (bb i (tag i g))
  | bc (g i) : Turn (ba g) (bb i (tag i g)) (ab (flip g i))
  | cb (g i) : Turn (bb i (tag i g)) (ba g) (ba (flip g i))

variable {d e t r : Ray}
theorem Turn.rev (h : Turn d e t) : Turn e d (J t) := by
  cases h with
  | aa g i => rw [Jbb]; simpa only [twice] using aa (flip g i) i
  | bc g i => exact cb g i
  | cb g i => exact bc g i

theorem Turn.rot (h : Turn d e t) : Turn (J d) t e := by
  cases h with
  | aa g i => exact bc g i
  | bc g i => exact aa g i
  | cb g i => rw [Jbb]; simpa only [twice] using cb (flip g i) i

theorem Turn.det (h : Turn d e t) (k : Turn d e r) : t = r := by
  cases h with
  | aa g i =>
    generalize ha : flip g i = v at k
    cases k
    rw [flip_inj ha]
  | bc g i => cases k; rfl
  | cb g i => generalize tag i g = c at k; cases k; rfl

def Adj (d e : Ray) := ∃ t, Turn d e t
def side (d e : Ray) := if h : Adj d e then h.choose else d
theorem Adj.turn (h : Adj d e) : Turn d e (side d e) := by
  rw [side,dite_eq_left h]; exact h.choose_spec
theorem Turn.side_eq (h : Turn d e t) : side d e = t := (Adj.turn ⟨_,h⟩).det h
theorem Turn.adj (h : Turn d e t) : Adj d e := ⟨_,h⟩
theorem Adj.symm (h : Adj d e) : Adj e d := h.turn.rev.adj
theorem Adj.child (h : Adj d e) : Adj (J d) (side d e) := h.turn.rot.adj
theorem Adj.reflect (h : Adj d e) : side (J d) (side d e) = e := h.turn.rot.side_eq
theorem Adj.swap (h : Adj d e) : side e d = J (side d e) := h.turn.rev.side_eq
theorem Adj.other (h : Adj d e) : side (side d e) (J d) = J e := h.turn.rot.rev.side_eq
end Straight

end
end IU1077.Cap.Development
