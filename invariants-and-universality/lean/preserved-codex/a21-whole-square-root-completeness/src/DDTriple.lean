import DDLoss
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


def triple (x : Tape Letter) (a : ℤ) (w : List Letter) (q : ℕ) :=
  occurs x (a-q) w ∧ occurs x a w ∧ occurs x (a+q) w

variable {x : Tape Letter} {a : ℤ} {w : List Letter} {q : ℕ}

theorem occurs_shift {p : ℤ} (h : occurs x a w) : occurs (shiftTo x p) (a-p) w := by
  intro i hi
  rw [shiftTo,show p+(a-p+(i:ℤ)) = a+i by omega]
  exact h i hi

theorem triple_center {p : ℤ} (h : triple x a w q) (hl : a ≤ p) (hr : p < a+q) :
    centered (shiftTo x p) w q := by
  refine ⟨a-p,by omega,by omega,?_,occurs_shift h.2.1,?_⟩
  · rw [show a-p-q=a-q-p by omega]
    exact occurs_shift h.1
  rw [show a-p+q=a+q-p by omega]
  exact occurs_shift h.2.2

theorem block_triple {l : ℕ} (h : occurs x a (repeatWord (l-1) w)) (hw : w.length = q)
    (i : Fin (l-3)) : triple x (a+q+i.val*(q:ℤ)) w q := by
  have he : repeatWord (l-1) w = cat (fun _ : Fin (l-1) => w) := by
    rw [cat,List.ofFn_const]; rfl
  rw [he] at h
  have ha (r : ℕ) (hr : r < l-1) : occurs x (a+r*(q:ℤ)) w :=
    cat_occurs (fun _ : Fin (l-1) => hw) h ⟨r,hr⟩
  refine ⟨?_,?_,?_⟩
  · convert ha i.val (by omega) using 1
    ring
  · convert ha (i.val+1) (by omega) using 1
    push_cast
    ring
  convert ha (i.val+2) (by omega) using 1
  push_cast
  ring

theorem cyclic_triple (hw : w.length = q) : triple (cyclic w) 0 w q := by
  subst q
  have h (i : ℕ) (hi : i < w.length) : w[i]? = some (cyclic w i) := by
    rw [cyclic,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast,
      List.getElem?_eq_getElem hi,Option.getD_some]
  refine ⟨fun i hi => ?_,fun i hi => by simpa using h i hi,fun i hi => ?_⟩
  · rw [show (0:ℤ)-w.length+i = i-w.length by omega]
    simpa [cyclic] using h i hi
  simpa [cyclic] using h i hi

theorem run_shift {N l : ℕ} {f : Fin N → List Letter} {p : ℤ}
    (h : runAt x a q l f) : runAt (shiftTo x p) (a-p) q l f := by
  intro i
  rw [show a-p+i.val*(l:ℤ)*q = a+i.val*(l:ℤ)*q-p by omega]
  exact occurs_shift (h i)

end ToralAbC.Nested.Descent.Shift.Paired
