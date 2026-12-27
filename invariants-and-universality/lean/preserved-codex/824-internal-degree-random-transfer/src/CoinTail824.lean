import CoinSchedule824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def tailSet (M : Sets.{u}) (F n i t : M.obj) :=
  ∃ j, M.mem j (M.succ n) ∧ M.mem i (M.succ j) ∧ covered M (M.app F j) n t
def tailBound (M : Sets.{u}) (F K n i : M.obj) :=
  ∃ D, (∀ t, tailSet M F n i t → M.mem t D) ∧ ∃ J, packs M (M.app K i) n D J
def tailF (w d F n i t : Nat) :=
  someQ (both (either (.eq 0 (n+1)) (.mem 0 (n+1)))
    (both (either (.eq (i+1) 0) (.mem (i+1) 0))
      (someQ (both (cell (F+2) 1 0) (atLevelF (w+2) (d+2) 0 (n+2) (t+2))))))
def tailBoundF (w d F K n i : Nat) :=
  someQ (both (.all (.imp (tailF (w+2) (d+2) (F+2) (n+2) (i+2) 0) (.mem 0 1)))
    (someQ (someQ (both (cell (K+3) (i+3) 0) (packsF 0 (n+3) 2 1 (d+3))))))
include h
theorem tail_ok (v : Nat → M.obj) (w d F n i t : Nat) (a : v w = M.omega) (b : v d = M.two)
    {D : M.obj} (m : M.Map (v F) M.omega D) (nn : nat M (v n)) :
    (tailF w d F n i t).holds M.mem v ↔ tailSet M (v F) (v n) (v i) (v t) := by
  have l := fun j U => level_ok h (push U (push j v)) (w+2) (d+2) 0 (n+2) (t+2) a b nn
  simp only [tailF,some_ok,both_ok,either_ok,eq_ok,mem_ok,cell_ok _ h,l,push,tailSet,← h.succ_iff]
  refine exists_congr fun j => and_congr_right fun e => and_congr Iff.rfl ?_
  simp only [h.cell_app m (h.lt_nat (h.succ_nat nn) e),exists_eq_left']

theorem bound_ok (v : Nat → M.obj) (w d F K n i : Nat) (a : v w = M.omega) (b : v d = M.two)
    {D : M.obj} (m : M.Map (v F) M.omega D) (g : regVec M (v K)) (nn : nat M (v n))
    (ni : nat M (v i)) :
    (tailBoundF w d F K n i).holds M.mem v ↔ tailBound M (v F) (v K) (v n) (v i) := by
  have l := fun B t => tail_ok h (push t (push B v)) (w+2) (d+2) (F+2) (n+2) (i+2) 0 a b m nn
  have p := fun B J k => packs_ok h (push k (push J (push B v))) 0 (n+3) 2 1 (d+3) b
  simp only [tailBoundF,some_ok,both_ok,all_ok,imp_ok,mem_ok,l,p,cell_ok _ h,push,h.cell_app g ni,
    exists_eq_left',tailBound]

variable {F K n k D : M.obj}
theorem tail_zero (z : choice M) (m : M.Map F M.omega D) (e : budget M k K)
    (s : ∀ i, nat M i → smallOpen M (M.app F i) (M.app K (M.succ i))) (nn : nat M n) :
    tailBound M F K n M.empty := by
  have step (i) (ni : nat M i) (r : tailBound M F K n (M.succ i)) : tailBound M F K n i := by
    obtain ⟨A,g,p⟩ := r
    obtain ⟨B,t,y⟩ := s i ni _ nn
    rw [e.2.2 i ni] at p y
    refine ⟨_,?_,packs_union h z (e.1.2 i ni).1 nn p y⟩
    rintro x ⟨j,l,u,b⟩
    apply (cup_ok h ..).mpr
    rcases (h.succ_iff ..).mp u with rfl|v
    · exact .inr (t _ b)
    · exact .inl (g x ⟨j,l,(h.step_le (h.lt_nat (h.succ_nat nn) l) ni).mpr v,b⟩)
  apply Classical.byContradiction
  intro no
  let v := push M.omega (push M.two (push F (push K fun _ => n)))
  have r : ∀ i, nat M i → ¬tailBound M F K n i := by
    intro i ni
    refine h.omega_induction (fun i => nat M i → ¬tailBound M F K n i)
      (.imp (.mem 0 1) (neg (tailBoundF 1 2 3 4 5 0))) v ?_
      (fun _ => no) (fun i ni a _ t => a ni (step _ ni t)) i ni ni
    intro i
    rw [imp_ok,mem_ok,neg_ok]
    refine imp_congr_right fun ni => not_congr (bound_ok h (push i v) 1 2 3 4 5 0 rfl rfl m e.1 nn ni)
  apply r _ (h.succ_nat nn)
  refine ⟨M.empty,?_,M.empty,fun _ a => False.elim (h.empty_spec _ a),
    fun _ _ _ _ _ a => False.elim (h.empty_spec _ a)⟩
  rintro x ⟨j,l,b,_⟩
  have nj := h.lt_nat (h.succ_nat nn) l
  have u := (h.step_le nj nn).mp b
  rcases (h.succ_iff ..).mp l with rfl|v'
  · exact False.elim (h.no_loop _ u)
  · exact False.elim (h.no_loop _ ((ZF.downward h.omega_ord nn).1 _ v' _ u))
end Brief824.Degree
