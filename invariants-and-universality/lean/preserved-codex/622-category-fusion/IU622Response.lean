import IU622Board
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def side (b : Prop) (x y : N M) := if b then x else y
def ist (s : M.obj) (r : N M) := val M s (cp (lo r) (lo (hi r)))
def iist (s : M.obj) (r u : N M) := val M s (cp (cp (lo r) (lo (hi r))) u)
def moveP (b : Prop) (s : M.obj) (r u : N M) := side b (ist s r) u
def moveQ (b : Prop) (s : M.obj) (r u : N M) := side b u (iist s r u)
def start (m : N M) := cp 0 (cp 0 (blank m))
def before (b : Prop) (s : M.obj) (m r : N M) :=
  side b (act m (hi (hi r)) (ist s r)) (hi (hi r))
def turn (b : Prop) (s : M.obj) (m r u : N M) :=
  cp (S (lo r)) (cp (cp (lo (hi r)) (cp (moveP b s r u) (moveQ b s r u)))
    (act m (act m (hi (hi r)) (moveP b s r u)) (moveQ b s r u)))

theorem turn_form (b : Prop) (s : M.obj) (m r u : N M) :
    ∃ z, before b s m (turn b s m r u) = act m (act m (before b s m r) u) z := by
  by_cases p : b
  · exact ⟨ist s (turn b s m r u),by simp only [before,turn,side,p,ite_true,hi_cp,moveP,moveQ]⟩
  · exact ⟨iist s r u,by simp only [before,turn,side,p,ite_false,hi_cp,moveP,moveQ]⟩

theorem numSide (b : Prop) (u : Num A i) (v : Num A j) :
    Num A (fun a => side b (i a) (j a)) := by
  by_cases p : b
  · simpa only [side,p,ite_true] using u
  · simpa only [side,p,ite_false] using v

theorem numBefore (b : Prop) (s : V A f) (hm : Num A i) (hr : Num A j) :
    Num A (fun a => before b (f a) (i a) (j a)) := by
  unfold before ist
  apply numSide
  · apply numAct <;> fd
  · fd

theorem numTurn (b : Prop) (s : V A f) (hm : Num A i) (hr : Num A j) (hu : Num A k) :
    Num A (fun a => turn b (f a) (i a) (j a) (k a)) := by
  unfold turn moveP moveQ ist iist
  repeat' first | with_reducible apply numSide | with_reducible apply numAct | fo2

/-- The dense open set at a state only asks for a legal response when the
point is compatible with the position already reached. -/
def Response (b : Prop) (s : M.obj) (m r w : N M) :=
  ∃ u, ∀ x y, Rect M m x y (before b s m r) → Rect M m x y w →
    Rect M m x y (before b s m (turn b s m r u))

theorem response_d (b : Prop) (s : V A f) (hm : Num A i) (hr : Num A j) (hw : Num A k) :
    D A (fun a => Response b (f a) (i a) (j a) (k a)) := by
  unfold Response
  repeat' first | with_reducible apply rect_d | with_reducible apply numBefore |
    with_reducible apply numTurn | fo1

theorem signal_real {P : N M → N M → Prop}
    (d : D (base M).up.up (fun a => P (asN M a.1.2) (asN M a.2))) :
    ∃ A : Real M, ∀ i j, Signal A i j ↔ P i j := by
  have predD : D (base M) (fun z => ∃ i j, z = (cp i j).v ∧ P i j) := by
    apply D.exN; apply D.exN
    exact D.and (by fd) d
  obtain ⟨s,h⟩ := sep M.omega predD
  refine ⟨⟨s,fun _ a => ((h _).mp a).1⟩,?_⟩
  intro i j
  change M.mem (cp i j).v s ↔ _
  rw [h,and_iff_right (cp i j).ok]
  constructor
  · rintro ⟨i',j',e,p⟩
    obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e)
    exact p
  · exact fun p => ⟨i,j,rfl,p⟩

theorem response_real (b : Prop) (s : M.obj) (m : N M) :
    ∃ a, DenseAt m a ∧ ∀ r w, Signal a r w ↔ Response b s m r w := by
  obtain ⟨a,e⟩ := signal_real (P:=Response b s m) (by apply response_d <;> fo)
  refine ⟨a,?_,e⟩
  intro r v
  let z := before b s m (turn b s m r v)
  refine ⟨act m v z,(e _ _).mpr ⟨v,?_⟩,?_⟩
  · intro x y h q
    obtain ⟨k,hk⟩ := turn_form b s m r v
    unfold z at q
    rw [hk] at q ⊢
    exact rect_merge h q
  · intro i hi
    rw [act_i _ _ hi]; exact prePut _ _

def choiceP (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) (r u : N M) :=
  Rect M m x y (before b s m (turn b s m r u))

def chooseMove (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) (r : N M) :=
  least (choiceP b s m x y r)

def advance (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) (_ r : N M) :=
  turn b s m r (chooseMove b s m x y r)
def run (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) :=
  iter (start m) (advance b s m x y)

theorem move_num (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) (hr : Num A j) :
    Num A (fun a => chooseMove b s m x y (j a)) := by
  unfold chooseMove
  apply numLeast
  unfold choiceP
  repeat' first | with_reducible apply rect_d | with_reducible apply numBefore |
    with_reducible apply numTurn | fo1

theorem advStep (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) : Step (advance b s m x y) :=
  fun _ hr => numTurn b (V.const _) (Num.const _) hr (move_num b s m x y hr)

theorem run_in (b : Prop) (s : M.obj) (m : N M) (x y : M.obj) : Inside (run b s m x y) := by
  apply graph_exists
  unfold run
  apply Num.iter (Num.const _) (by fo)
  apply advStep <;> fo

def Meets (M : Model.{u}) (m : N M) (a : Real M) (x y : M.obj) :=
  ∀ j, ∃ w, Signal a j w ∧ Rect M m x y w

theorem plays_point {b : Prop} {s x y : M.obj} {m : N M}
    (h0 : Rect M m x y (before b s m (start m)))
    (h : ∀ r, ∃ w, Response b s m r w ∧ Rect M m x y w) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ n, if b then p n = val M s (cp n (history p q n))
        else q n = val M s (cp (cp n (history p q n)) (p n))) ∧
      Yields M m p q x y := by
  let R := run b s m x y
  let U := fun i => chooseMove b s m x y (R i)
  let p := fun i => moveP b s (R i) (U i)
  let q := fun i => moveQ b s (R i) (U i)
  have hr : Inside R := run_in b s m x y
  have hu : Inside U := graph_exists (move_num b s m x y ((FnV.fixed hr).call (by fo)))
  have hp : Inside p := by
    obtain ⟨_,e⟩ := hr.repr
    obtain ⟨_,k⟩ := hu.repr
    unfold p moveP ist
    rw [e,k]; apply graph_exists; apply numSide <;> fd
  have hq : Inside q := by
    obtain ⟨_,e⟩ := hr.repr
    obtain ⟨_,k⟩ := hu.repr
    unfold q moveQ iist
    rw [e,k]; apply graph_exists; apply numSide <;> fd
  have zero : R 0 = start m := iter_zero _ (advStep b s m x y)
  have nxt : ∀ i, R (S i) = turn b s m (R i) (U i) := iter_succ _ (advStep b s m x y)
  have key : ∀ n, lo (R n) = n ∧ lo (hi (R n)) = history p q n ∧
      hi (hi (R n)) = play m p q n ∧ Rect M m x y (before b s m (R n)) := by
    apply D.ind (r:=fun n => lo (R n) = n ∧ lo (hi (R n)) = history p q n ∧
      hi (hi (R n)) = play m p q n ∧ Rect M m x y (before b s m (R n)))
    · obtain ⟨_,k⟩ := hp.repr
      obtain ⟨_,l⟩ := hq.repr
      obtain ⟨_,t⟩ := hr.repr
      rw [k,l,t]
      repeat' first | with_reducible apply rect_d | with_reducible apply numBefore |
        with_reducible apply numPlay | fo7
    · rw [zero,hist_zero hp hq]
      have e : play m p q 0 = blank m := iter_zero _ (play_step m hp hq)
      exact ⟨by simp [start],by simp [start],by simp [start,e],h0⟩
    · rintro i ⟨n₁,n₂,n₃,ok⟩
      rw [nxt]
      refine ⟨by simp only [turn,lo_cp,n₁],?_,?_,?_⟩
      · rw [hist_s hp hq]
        simp only [turn,hi_cp,lo_cp]
        exact congrArg (fun z => cp z (cp (p i) (q i))) n₂
      · rw [play_s m hp hq]
        simp only [turn,hi_cp,n₃]
        rfl
      · obtain ⟨w,⟨u,v⟩,fit⟩ := h (R i)
        exact (least_spec (P:=choiceP b s m x y (R i)) (by
          unfold choiceP
          repeat' first | with_reducible apply rect_d | with_reducible apply numBefore |
            with_reducible apply numTurn | fo1) ⟨u,v x y ok fit⟩).1
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro i
    obtain ⟨a,t,_,_⟩ := key i
    by_cases z : b <;> simp only [p,q,moveP,moveQ,side,z,ite_true,ite_false,ist,iist,a,t]
  · intro i
    have h' := (key i).2.2.2
    rw [← (key i).2.2.1]
    by_cases z : b
    · simp only [before,side,z,ite_true] at h'
      exact rect_back h'
    · simpa only [before,side,z,ite_false] using h'

end IU622F
