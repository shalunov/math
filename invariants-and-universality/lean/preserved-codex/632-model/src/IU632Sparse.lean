import IU632SparsePool
import IU632SparseReal
import IU632LiftGame

/-! Play on a sparse copy of Cantor space. The state records the full
history and the word played through the preceding response. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {s : Fn M}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace Sparse
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i w : Γ → N M}

def key (i w : N M) := cp i (lo w)
def index (i w : N M) := plus (key i w) (lo (hi w))
def chooseMove (s : Fn M) (x : Real M) (i w : N M) := move s x (key i w) (index i w)
def answer (s : Fn M) (x : Real M) (i w : N M) :=
  s (cp (key i w) (chooseMove s x i w))
def advance (s : Fn M) (x : Real M) (i w : N M) :=
  let a := chooseMove s x i w
  let b := answer s x i w
  cp (cp (lo w) (cp a b)) (put (put (hi w) a) (lo b))
def state (s : Fn M) (x : Real M) := iter (cp 0 0) (advance s x)
def first (s : Fn M) (x : Real M) (i : N M) := chooseMove s x i (state s x i)
def second (s : Fn M) (x : Real M) (i : N M) := answer s x i (state s x i)
def output (s : Fn M) (x : Real M) := witness (second s x)

theorem num_first (hs : Inside s) (hx : RV A x) (hi : Num A i) (hw : Num A w) :
    Num A (fun t => chooseMove s (x t) (i t) (w t)) :=
  num_move hs hx (hi.cp hw.lo) ((hi.cp hw.lo).add hw.hi.lo)

theorem num_second (hs : Inside s) (hx : RV A x) (hi : Num A i) (hw : Num A w) :
    Num A (fun t => answer s (x t) (i t) (w t)) :=
  (FnV.fixed hs).call ((hi.cp hw.lo).cp (num_first hs hx hi hw))

theorem num_advance (hs : Inside s) (hx : RV A x) (hi : Num A i) (hw : Num A w) :
    Num A (fun t => advance s (x t) (i t) (w t)) := by
  have a := num_first hs hx hi hw
  have b := num_second hs hx hi hw
  exact (hw.lo.cp (a.cp b)).cp ((hw.hi.put a).put b.lo)

theorem num_state (hs : Inside s) (hx : RV A x) (hi : Num A i) :
    Num A (fun t => state s (x t) (i t)) :=
  Num.iter (s:=fun t => advance s (x t)) (Num.const _) hi
    (num_advance hs hx.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem fn_second (hs : Inside s) (hx : RV A x) :
    FnV A (fun t => second s (x t)) :=
  num_second hs hx.up (Num.norm (V.last _)) (num_state hs hx.up (Num.norm (V.last _)))

theorem rv_output (hs : Inside s) (hx : RV A x) :
    RV A (fun t => output s (x t)) := (fn_second hs hx).response.tape

theorem first_in (hs : Inside s) (x : Real M) : Inside (first s x) :=
  graph_exists (num_first hs (.const x) (Num.norm (V.root M))
    (num_state hs (.const x) (Num.norm (V.root M))))

theorem second_in (hs : Inside s) (x : Real M) : Inside (second s x) :=
  (fn_second (A:=base M) hs (.const x)).internal M.empty

theorem state_in (hs : Inside s) (x : Real M) : Inside (state s x) :=
  graph_exists (num_state hs (.const x) (Num.norm (V.root M)))

theorem advance_step (hs : Inside s) (x : Real M) : Step (advance s x) :=
  fun h k => num_advance hs (.const x) h k

theorem eq_zero (hs : Inside s) (x : Real M) : state s x 0 = cp 0 0 :=
  iter_zero _ (advance_step hs x)

theorem eq_succ (hs : Inside s) (x : Real M) (i : N M) :
    state s x (S i) = cp (cp (lo (state s x i)) (cp (first s x i) (second s x i)))
      (put (put (hi (state s x i)) (first s x i)) (lo (second s x i))) :=
  iter_succ _ (advance_step hs x) _

theorem history_eq (hs : Inside s) (x : Real M) (i : N M) :
    history (first s x) (second s x) i = lo (state s x i) := by
  apply hist_calc (c:=fun j => lo (state s x j)) (first_in hs x) (second_in hs x)
    (Computes.self (state_in hs x)).left.1
  · rw [eq_zero hs, lo_cp]
  · intro j
    rw [eq_succ hs, lo_cp]

theorem word_eq (hs : Inside s) (x : Real M) (i : N M) :
    word (first s x) (second s x) i = hi (state s x i) := by
  apply word_calc (c:=fun j => hi (state s x j)) (first_in hs x) (second_in hs x)
    (Computes.self (state_in hs x)).right.1
  · rw [eq_zero hs, hi_cp]
  · intro j
    rw [eq_succ hs, hi_cp]

theorem matched (hs : Inside s) {x : Real M} (hx : Fits s x) (n : N M) :
    Matches x (hi (state s x n)) := by
  apply D.ind (r:=fun j => Matches x (hi (state s x j))) _ _ _ n
  · unfold Matches
    rw [← (state_in hs x).graph.fun_eq, ← (bitIn x).graph.fun_eq]
    fw
  · rw [eq_zero hs, hi_cp]
    intro j hj
    rw [lo_zero] at hj
    exact (lt0 j hj).elim
  · intro j ih
    rw [eq_succ hs, hi_cp]
    exact task hs hx ih (leP (key j (state s x j)) _) (leQ _ _)

theorem input_eq (hs : Inside s) {x : Real M} (hx : Fits s x) :
    input (first s x) (second s x) = x := by
  have hp := first_in hs x
  have hq := second_in hs x
  apply Real.by_bit
  intro i
  have l := tll (next i) ((words hp hq).size (S i))
  rw [read_bit hp hq l, word_eq hs x]
  rw [word_eq hs x] at l
  exact (matched hs hx _ _ l).symm

theorem lift {R : M.obj} (hs : LiftWin R s) {x : Real M} (hx : Fits s x) :
    cls (output s x) = read M R x.v := by
  have h := hs.2 _ _ (first_in hs.1 x) (second_in hs.1 x) (fun i => by
    rw [history_eq hs.1 x]
    rfl)
  rwa [input_eq hs.1 hx] at h

theorem d_ag {y : Γ → Real M} (hx : RV A x) (hy : RV A y) (hi : Num A i) :
    D A (fun t => Ag (x t) (y t) (i t)) := by
  unfold Ag
  apply D.allN
  exact ((Num.norm (V.last A)).lt hi.up).imp (Num.eq hx.bit hy.bit)

/-- Determine the first n rounds from the initial bits already needed at
round n-1 and the new prefix stamp in that round. -/
theorem stable (hs : Inside s) (x : Real M) (n : N M) :
    ∃ m, ∀ z : M.obj, Ag x (view M z) m → state s x n = state s (view M z) n := by
  apply D.ind (r:=fun i => ∃ m, ∀ z : M.obj,
    Ag x (view M z) m → state s x i = state s (view M z) i) _ _ _ n
  · repeat' first | with_reducible apply d_ag | with_reducible apply num_state hs | fo5
  · exact ⟨0, fun z _ => (eq_zero hs x).trans (eq_zero hs (view M z)).symm⟩
  rintro i ⟨m, ih⟩
  let l := length s (index i (state s x i))
  refine ⟨plus m l, fun z h => ?_⟩
  have e := ih z fun j hj => h j (tll hj (leP m l))
  have tabSame := tab_eq (r:=x) (s:=view M z) (n:=l)
    (fun j hj => h j (tll hj (leQ m l)))
  have ef : first s x i = first s (view M z) i := by
    unfold first chooseMove move
    rw [← e, tabSame]
  have eg : second s x i = second s (view M z) i := by
    change s (cp (key i (state s x i)) (first s x i)) =
      s (cp (key i (state s (view M z) i)) (first s (view M z) i))
    rw [e, ef]
  rw [eq_succ hs, eq_succ hs, e, ef, eg]

theorem continuous (hs : Inside s) : Cont (output s) := by
  intro x n
  obtain ⟨m, hm⟩ := stable hs x n
  refine ⟨m, fun y h i hi => ?_⟩
  have e := hm y.v
  rw [view_eq] at e
  have hhist : history (first s x) (second s x) n = history (first s y) (second s y) n := by
    rw [history_eq hs, history_eq hs, e h]
  have he := ((history_exact (first_in hs x) (second_in hs x) (first_in hs y)
    (second_in hs y) n).mp hhist i hi).2
  unfold output witness
  rw [(second_in hs x).response.bit_tape, (second_in hs y).response.bit_tape,
    response, response, he]

end Sparse

/-- Lift a full quotient image continuously along a single sparse copy of
Cantor space. All word, history and strategy tables belong to the model. -/
theorem sparse_reduction {R : M.obj} {s : Fn M} (hr : LiftRelation M R) (hs : LiftWin R s) :
    ∃ H : Real M → Real M, Acts H ∧ Cont H ∧ Reduces H ∧
      ∀ r, ∃ x : Real M, cls (H r) = read M R x.v := by
  obtain ⟨X, act, cont, red, fit⟩ := sparse_real (Sparse.pool_chain hs.1)
  let H := fun r => Sparse.output s (X r)
  have eq (r) : cls (H r) = read M R (X r).v := Sparse.lift hs (fit r)
  refine ⟨H, acts_of_rv (Sparse.rv_output hs.1 (act.rv (RV.view (V.root M)))),
    ?_, ?_, fun r => ⟨X r, eq r⟩⟩
  · intro r n
    obtain ⟨m, hm⟩ := Sparse.continuous hs.1 (X r) n
    obtain ⟨k, hk⟩ := cont r m
    exact ⟨k, fun t h => hm (X t) (hk t h)⟩
  · intro r t
    rw [← cls_eq, eq, eq, hr.2, red r t]

end InvariantsUniversality.Chapter6.InternalJ
