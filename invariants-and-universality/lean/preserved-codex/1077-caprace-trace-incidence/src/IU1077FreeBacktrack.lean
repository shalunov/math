import IU1077BoundaryTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}

/-- Free path equivalence has only one nonstructural rule. It erases
an adjacent inverse pair. There is no facial substitution. -/
inductive Backtrack (f : E →* G) : Node f → Node f →
    List (Dart f) → List (Dart f) → Prop
  | keep {x y p} : Travel f x y p → Backtrack f x y p p
  | symm {x y p q} : Backtrack f x y p q → Backtrack f x y q p
  | trans {x y p q r} : Backtrack f x y p q → Backtrack f x y q r → Backtrack f x y p r
  | chain {x y z p q r w} : Backtrack f x y p q → Backtrack f y z r w →
      Backtrack f x z (p ++ r) (q ++ w)
  | erase (d) : Backtrack f (source f d) (source f d) [d,flip f d] []

variable {x y z : Node f} {l p q r w : List (Dart f)}
theorem reversed_twice (p : List (Dart f)) : reversed f (reversed f p) = p := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    change reversed f (reversed f ([d] ++ p)) = _
    rw [reverse_join,reverse_join,ih]
    change [flip f (flip f d)] ++ p = _
    rw [flip_flip]; rfl

namespace Backtrack

theorem valid (h : Backtrack f x y p q) : Travel f x y p ∧ Travel f x y q := by
  induction h with
  | keep t => exact ⟨t,t⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1,ik.2⟩
  | chain _ _ ih ik => exact ⟨.chain ih.1 ik.1,.chain ih.2 ik.2⟩
  | erase d => exact ⟨.spur d,.idle _⟩

theorem before (h : Travel f x y l) (k : Backtrack f y z p q) :
    Backtrack f x z (l ++ p) (l ++ q) := .chain (.keep h) k

theorem after (h : Backtrack f x y p q) (k : Travel f y z r) :
    Backtrack f x z (p ++ r) (q ++ r) := .chain h (.keep k)

theorem undo (h : Travel f x y p) : Backtrack f x x (p ++ reversed f p) [] := by
  induction h with
  | idle => exact .keep (.idle _)
  | step e s g => exact .erase (dart f e s g)
  | chain hp _ ip iq =>
    have h₁ := (iq.before hp).after hp.reverse
    simp only [List.append_assoc,List.nil_append] at h₁
    rw [reverse_join,List.append_assoc]
    exact .trans h₁ ip

theorem undo_left (h : Travel f x y p) : Backtrack f y y (reversed f p ++ p) [] := by
  simpa only [reversed_twice] using undo h.reverse

/-- Remove a common trailing path from a difference of two paths. -/
theorem suffix (hp : Travel f x y p) (hq : Travel f x y q) (hr : Travel f y z r) :
    Backtrack f x x ((p ++ r) ++ reversed f (q ++ r)) (p ++ reversed f q) := by
  rw [reverse_join]
  simpa only [List.append_assoc,List.nil_append] using ((undo hr).before hp).after hq.reverse

theorem telescope (hp : Travel f x y p) (hq : Travel f x y q) (hr : Travel f x y r)
    (ha : Backtrack f x x (p ++ reversed f q) l)
    (hb : Backtrack f x x (q ++ reversed f r) w) :
    Backtrack f x x (p ++ reversed f r) (l ++ w) := by
  apply Backtrack.trans _ (ha.chain hb)
  simpa only [List.append_assoc,List.nil_append] using
    (((undo_left hq).symm.before hp).after hr.reverse)

end Backtrack
end IU1077.Cap.Development.Incidence
