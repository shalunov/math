import IU1077RawCorners
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- The two old sides of the split remain identified in the new quotient. -/
theorem split_corner (p q : List (Port f)) (a : Port f) :
    corner (p ++ a :: mate a :: q) p.length =
      corner (p ++ a :: mate a :: q) (p.length+2) :=
  joined (first p q a) (second p q a)

/-- Choose the earlier copy of the split corner, including a split at either end. -/
def widen (t i : ℕ) := if i ≤ t then i else i+2

def push (p q : List (Port f)) (a : Port f) (i : ℕ) :=
  corner (p ++ a :: mate a :: q) (widen p.length i)

/-- In the reverse direction only the intervening corner gets the extra value. -/
def pop (p q : List (Port f)) (i : ℕ) : Option (Vertex (p ++ q)) :=
  if i = p.length+1 then none else some (corner (p ++ q) (eraseTwo p.length i))

theorem push_start (p q : List (Port f)) (a : Port f) (i : ℕ) :
    push p q a i = corner (p ++ a :: mate a :: q) (skipTwo p.length i) := by
  by_cases he : i = p.length
  · subst i
    simpa only [push,widen,skipTwo,le_refl,ite_true,lt_self_iff_false,ite_false] using
      split_corner p q a
  unfold push
  rw [show widen p.length i = skipTwo p.length i by
    unfold widen skipTwo; split_ifs <;> omega]

theorem push_end (p q : List (Port f)) (a : Port f) (i : ℕ) :
    push p q a (i+1) = corner (p ++ a :: mate a :: q) (skipTwo p.length i + 1) := by
  unfold push
  rw [show widen p.length (i+1) = skipTwo p.length i + 1 by
    unfold widen skipTwo; split_ifs <;> omega]

theorem push_ok (p q : List (Port f)) (a : Port f) : Compatible (p ++ q) (push p q a) := by
  constructor
  · rw [push_start,show skipTwo p.length (p ++ q).length = (p ++ a :: mate a :: q).length by
      simp only [List.length_append,List.length_cons,skipTwo]; split <;> omega,wrap]
    simp [push,widen]
  intro i j b s t
  rw [push_start,push_end]
  exact joined (retained s a) (retained t a)

theorem pop_start (p q : List (Port f)) (i : ℕ) :
    pop p q (skipTwo p.length i) = some (corner (p ++ q) i) := by
  unfold pop
  rw [ite_eq_right (by unfold skipTwo; split <;> omega :
    skipTwo p.length i ≠ p.length + 1),
    show eraseTwo p.length (skipTwo p.length i) = i by
      unfold eraseTwo skipTwo; split_ifs <;> omega]

theorem pop_end (p q : List (Port f)) (i : ℕ) :
    pop p q (skipTwo p.length i + 1) = some (corner (p ++ q) (i+1)) := by
  unfold pop
  rw [ite_eq_right (by unfold skipTwo; split <;> omega :
    skipTwo p.length i + 1 ≠ p.length + 1),
    show eraseTwo p.length (skipTwo p.length i + 1) = i+1 by
      unfold eraseTwo skipTwo; split_ifs <;> omega]

theorem pop_ok (h : Stitched f (p ++ q)) (hf : Fresh p q a) :
    Compatible (p ++ a :: mate a :: q) (pop p q) := by
  have nd := (Stitched.stitch p q a h hf).distinct
  constructor
  · have hn : (p ++ a :: mate a :: q).length = (p ++ q).length + 2 := by
      simp only [List.length_append,List.length_cons]; omega
    rw [hn,pop,ite_eq_right (by simp only [List.length_append]; omega :
      (p ++ q).length + 2 ≠ p.length + 1),
      show eraseTwo p.length ((p ++ q).length + 2) = (p ++ q).length by
        unfold eraseTwo; simp only [List.length_append]; split <;> omega,wrap]
    simp [pop,eraseTwo]
  intro i j b s t
  rcases split_at.mp s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨oi,u⟩
  · rw [At.unique nd t (second p q b)]
    simp [pop,eraseTwo]
  · rw [mate_mate] at t
    rw [At.unique nd t (first p q a)]
  obtain ⟨k,v,_⟩ := opposite_exists h u
  have hj := At.unique nd t (retained v a)
  have hi : i = skipTwo p.length (eraseTwo p.length i) := by
    unfold outside at oi
    unfold skipTwo eraseTwo; split_ifs <;> omega
  conv => lhs; arg 3; rw [hi]
  rw [hj,pop_start,pop_end,joined u v]

def insert (p q : List (Port f)) (a : Port f) :
    Vertex (p ++ q) → Vertex (p ++ a :: mate a :: q) := descend (push_ok p q a)

def leaf (p q : List (Port f)) (a : Port f) := corner (p ++ a :: mate a :: q) (p.length+1)

def remove (h : Stitched f (p ++ q)) (hf : Fresh p q a) :
    Vertex (p ++ a :: mate a :: q) → Option (Vertex (p ++ q)) := descend (pop_ok h hf)

theorem insert_corner (a : Port f) (hi : i ≤ (p ++ q).length) :
    insert p q a (corner (p ++ q) i) = push p q a i := descend_corner _ hi

theorem remove_corner (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hi : i ≤ (p ++ a :: mate a :: q).length) :
    remove h hf (corner (p ++ a :: mate a :: q) i) = pop p q i := descend_corner _ hi

theorem insert_split (p q : List (Port f)) (a : Port f) :
    insert p q a (corner (p ++ q) p.length) = corner (p ++ a :: mate a :: q) p.length := by
  rw [insert_corner a (by simp)]
  simp [push,widen]

end Raw
end IU1077.Cap.Development.Incidence.Sewing
