import ADUniformReader

/-! Positions of a word on an integer tape. A repeated block has a
literal periodic interior, with arbitrary signed starting coordinate. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

def occurs (x : Tape Letter) (a : ℤ) (w : List Letter) :=
  ∀ i : ℕ, i < w.length → w[i]? = some (x (a+i))

variable {x : Tape Letter} {a : ℤ} {w v : List Letter}

theorem left_occurs (h : occurs x a (w++v)) : occurs x a w := by
  intro i hi
  have he := h i (by rw [List.length_append]; omega)
  rwa [List.getElem?_append_left hi] at he

theorem right_occurs (h : occurs x a (w++v)) : occurs x (a+w.length) v := by
  intro i hi
  have he := h (w.length+i) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Nat.cast_add,← add_assoc] at he
  exact he

theorem cat_occurs {N q : ℕ} {f : Fin N → List Letter}
    (hl : ∀ i, (f i).length = q) (h : occurs x a (cat f)) (i : Fin N) :
    occurs x (a + (i.val:ℤ)*q) (f i) := by
  induction N generalizing a with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    unfold cat at h
    rw [List.ofFn_succ,List.flatten_cons] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using left_occurs h
    have ha := ih (a:=a+(f 0).length) (f:=fun j => f j.succ)
      (fun j => hl _) (right_occurs h) j
    rw [hl] at ha
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (q:ℤ),← add_assoc]
    exact ha

theorem exact_cyclic {r : ℕ} (h : occurs x a (repeatWord r w))
    {j : ℤ} (hj : 0 ≤ j) (hb : j < (r:ℤ)*w.length) :
    x (a+j) = cyclic w j := by
  have hp : 0 < (w.length:ℤ) := by
    by_contra! hn
    exact (hj.trans_lt hb).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
  have h₁ := Int.emod_nonneg j hp.ne'
  have h₂ := Int.emod_lt_of_pos j hp
  let k : Fin r := ⟨(j / w.length).toNat, by
    have hi := (Int.ediv_lt_iff_lt_mul hp).mpr hb
    have := Int.ediv_nonneg hj hp.le
    omega⟩
  have he : repeatWord r w = cat (fun _ : Fin r => w) := by
    rw [cat,List.ofFn_const]; rfl
  rw [he] at h
  have ht := cat_occurs (fun _ : Fin r => (rfl : w.length = w.length)) h k
  have hg := ht (j % w.length).toNat (by omega)
  have hk : (k.val:ℤ) = j/w.length := Int.toNat_of_nonneg (Int.ediv_nonneg hj hp.le)
  rw [hk,Int.toNat_of_nonneg h₁,add_assoc,add_comm (_*_),Int.emod_add_ediv_mul] at hg
  rw [cyclic,hg,Option.getD_some]

end ToralAbC.Nested.Descent.Shift
