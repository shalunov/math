import IU1077FacialReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
variable {x y z : Node f} {l p q r w : List (Dart f)}

namespace Sewing

/-- A contraction to the empty list by deletions alone. The last
constructor records the location of the first adjacent pair to cut. -/
inductive Closes (f : E →* G) : List (Dart f) → Prop
  | nil : Closes f []
  | pair (l r : List (Dart f)) (d) : Closes f (l ++ r) → Closes f (l ++ d :: flip f d :: r)

/-- The stack stores the darts needed to retrace the prefix just read. -/
inductive Reduced (f : E →* G) : List (Dart f) → Prop
  | nil : Reduced f []
  | one (d) : Reduced f [d]
  | more {d e l} : e ≠ flip f d → Reduced f (e::l) → Reduced f (d::e::l)

theorem Reduced.tail {d} (h : Reduced f (d::p)) : Reduced f p := by
  cases h with
  | one => exact .nil
  | more _ h => exact h

open scoped Classical
noncomputable section

def push (f : E →* G) (l : List (Dart f)) (d : Dart f) :=
  if ∃ s, l = d::s then l.tail else flip f d :: l

theorem pop (d : Dart f) (p) : push f (d::p) d = p := by simp [push]

theorem Reduced.push_on {d : Dart f} (h : Reduced f p) (hn : ¬∃ s, p = d::s) :
    Reduced f (flip f d::p) := by
  cases p with
  | nil => exact .one _
  | cons e q =>
    refine .more ?_ h
    rw [flip_flip]
    intro he; exact hn ⟨_,by rw [he]⟩

theorem Reduced.push_ok (h : Reduced f p) (d : Dart f) : Reduced f (push f p d) := by
  by_cases hn : ∃ s, p = d::s
  · obtain ⟨s,rfl⟩ := hn
    rw [pop]; exact h.tail
  rw [push,ite_eq_right hn]
  exact h.push_on hn

theorem Reduced.inverse (h : Reduced f p) (d : Dart f) :
    push f (push f p d) (flip f d) = p := by
  by_cases hn : ∃ s, p = d::s
  · obtain ⟨s,rfl⟩ := hn
    have he : ¬∃ t, s = flip f d :: t := by
      rintro ⟨t,rfl⟩
      cases h with | more h₀ _ => exact h₀ rfl
    rw [pop,push,ite_eq_right he,flip_flip]
  rw [show push f p d = flip f d :: p by rw [push,ite_eq_right hn],pop]

def scan (f : E →* G) (l p : List (Dart f)) := p.foldl (push f) l

theorem scan_join (l p q : List (Dart f)) : scan f l (p++q) = scan f (scan f l p) q :=
  List.foldl_append

theorem Reduced.scan_ok (h : Reduced f l) (p) : Reduced f (scan f l p) := by
  induction p generalizing l with
  | nil => exact h
  | cons d p ih => exact ih (h.push_ok d)

theorem scan_free (h : Backtrack f x y p q) (hl : Reduced f l) :
    scan f l p = scan f l q := by
  induction h generalizing l with
  | keep => rfl
  | symm _ ih => exact (ih hl).symm
  | trans _ _ ih ik => exact (ih hl).trans (ik hl)
  | chain _ _ ih ik => rw [scan_join,scan_join,ih hl]; exact ik (hl.scan_ok _)
  | erase d => exact hl.inverse d

/-- In a left-to-right scan, a pop changes only the cut between the
read prefix and the stack. A push adds one adjacent pair there. -/
theorem scan_closes (hp : Closes f (p ++ l)) (q : List (Dart f)) :
    Closes f ((p ++ q) ++ scan f l q) := by
  induction q generalizing p l with
  | nil => simpa only [List.append_nil,scan,List.foldl_nil] using hp
  | cons d q ih =>
    have step : Closes f ((p ++ [d]) ++ push f l d) := by
      by_cases hn : ∃ s, l = d::s
      · obtain ⟨s,rfl⟩ := hn
        rw [pop,List.append_assoc]; exact hp
      rw [push,ite_eq_right hn,List.append_assoc]
      exact .pair p l d hp
    have hh := ih step
    rw [List.append_assoc p [d] q] at hh
    exact hh

theorem nested (h : Backtrack f x x p []) : Closes f p := by
  have ht := scan_closes (p := []) (l := []) (f := f) .nil p
  rw [scan_free h .nil] at ht
  simpa only [List.nil_append,scan,List.foldl_nil,List.append_nil] using ht

end

theorem sew (P : PreDiagram f x r) :
    Closes f (bouquet P.faces ++ reversed f r) :=
  nested P.readback.symm.difference

end Sewing
end IU1077.Cap.Development.Incidence
