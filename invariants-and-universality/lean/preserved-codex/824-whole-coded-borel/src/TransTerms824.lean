import AlgCone824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
def termMap (M : Sets.{u}) (f : M.obj → M.obj) :=
  ∃ F, regVec M F ∧ ∀ i, nat M i → M.app F i = f i

variable {f g t : M.obj → M.obj} {i a b G : M.obj}
theorem term_nat (v : termMap M f) (ni : nat M i) : nat M (f i) := by
  obtain ⟨_,m,e⟩ := v
  rw [← e _ ni]
  exact (m.2 i ni).1

include h
theorem tm_by (p : Formula) (s : Nat → M.obj)
    (d : ∀ x, nat M x → ∀ y z, p.holds M.mem (push y (push z (push x s))) ↔ y = f x)
    (v : ∀ x, nat M x → nat M (f x)) : termMap M f := by
  exact h.tabulate (D := M.omega) (Y := M.omega) (fun x y => y = f x) p s d
    (fun i ni => ⟨_,v _ ni,rfl,fun _ x => x⟩)

theorem tm_const (a : nat M i) : termMap M (fun _ => i) :=
  tm_by h (.eq 0 3) (fun _ => i) (fun _ _ _ _ => Iff.rfl) (fun _ _ => a)

theorem tm_id : termMap M (fun x => x) :=
  tm_by h (.eq 0 2) (fun _ => M.empty) (fun _ _ _ _ => Iff.rfl) (fun _ => id)

theorem tm_succ (w : termMap M f) : termMap M (fun x => M.succ (f x)) := by
  obtain ⟨F,m,e⟩ := w
  refine tm_by h (Run.F.fetch 3 2 (Path.F.inc 0 1)) (fun _ => F) ?_ ?_
  · intro x n y z
    simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,Path.F.inc_ok h _,push,
      h.cell_app m n,Run.F.exists_at,e _ n]
  intro x n
  rw [← e _ n]
  exact h.succ_nat (m.2 _ n).1

theorem tm_branch (w : termMap M f) (u : termMap M g) (v : termMap M t) (a : M.obj) :
    termMap M (fun x => if M.mem (f x) a then g x else t x) := by
  obtain ⟨F,mf,ef⟩ := w
  obtain ⟨L,ml,el⟩ := u
  obtain ⟨R,mr,er⟩ := v
  refine tm_by h (Run.F.fetch 3 2 (either (both (.mem 0 5) (cell 6 3 1))
    (both (neg (.mem 0 5)) (cell 7 3 1)))) (push F (push a (push L fun _ => R))) ?_ ?_
  · intro x n y z
    simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,mem_ok,neg_ok,either_ok,push,
      h.cell_app mf n,h.cell_app ml n,h.cell_app mr n,Run.F.exists_at,ef _ n,el _ n,er _ n]
    split <;> grind
  intro x n
  rw [← el x n,← er x n]
  split
  · exact (ml.2 _ n).1
  · exact (mr.2 _ n).1

theorem tm_eq (w : termMap M f) (u : termMap M g) (v : termMap M t) (a : M.obj) :
    termMap M (fun x => if f x = a then g x else t x) := by
  have b := tm_branch h w u v (M.singleton a)
  simp only [Sets.singleton,h.pair_spec,or_self] at b
  exact b

noncomputable def fetchNat (M : Sets.{u}) (l F i : M.obj) :=
  if M.mem i l then M.app F i else M.empty

theorem tm_fetch (w : termMap M f) (m : M.Map G a M.omega) :
    termMap M (fun x => fetchNat M a G (f x)) := by
  obtain ⟨F,mf,ef⟩ := w
  refine tm_by h (Run.F.fetch 3 2 (either (both (.mem 0 5) (cell 6 0 1))
    (both (neg (.mem 0 5)) (.eq 1 7)))) (push F (push a (push G fun _ => M.empty))) ?_ ?_
  · intro x n y z
    simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,mem_ok,neg_ok,eq_ok,either_ok,push,
      h.cell_app mf n,Run.F.exists_at,ef _ n,fetchNat]
    by_cases b : M.mem (f x) a
    · simp only [b,h.cell_app m b,true_and,not_true_eq_false,false_and,or_false,ite_true,eq_comm]
    · simp [b]
  intro x _
  unfold fetchNat
  split
  · exact (m.2 _ (by assumption)).1
  exact h.zero_nat
end Brief824.Degree
