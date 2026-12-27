import IU881Cutoff
/-! Internal recursion on a history of row cutoffs. Each new cutoff
retains all earlier witnesses and the initial shared prefix. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

variable {T : N M → N M → N M}

def record (n w b : N M) := tab (S n) fun i => if i < n then look w i else b

theorem recordD {l : Γ → N M} (u : Num A i) (v : Num A j) (w : Num A l) :
    Num A fun t => record (i t) (j t) (l t) := by
  apply Num.tab u.s
  have k := Num.norm (V.last A)
  exact Num.cond (k.lt u.up) (v.up.look k) w.up

theorem record_at (n w b : N M) (e : k ≤ n) :
    look (record n w b) k = if k < n then look w k else b :=
  look_tab (a:=fun i => if i < n then look w i else b) (graph_exists (by fw)) (ltS.mpr e)

def threshold (T : N M → N M → N M) (i s : N M) := plus (lo s) (T i (hi s))

def advance (T : N M → N M → N M) (i s : N M) :=
  cp (threshold T i s) (record i (hi s) (threshold T i s))

theorem advance_step (h : Step T) : Step (advance T) := by
  intro Γ A i j u v
  have t := v.lo.add (h u v.hi)
  exact t.cp (recordD u v.hi t)

def stateAt (T : N M → N M → N M) (l n : N M) := iter (cp l 0) (advance T) n

def times (T : N M → N M → N M) (l n : N M) := lo (stateAt T l (S n))

def past (T : N M → N M → N M) (l n : N M) := hi (stateAt T l n)

theorem stateN (h : Step T) (l : N M) (u : Num A i) :
    Num A fun t => stateAt T l (i t) :=
  Num.iter (s:=fun _ => advance T) (Num.const _) u
    (advance_step h (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem times_inside (h : Step T) (l : N M) : Inside (times T l) :=
  graph_exists (stateN h l (Num.norm (V.root M)).s).lo

theorem times_eq (h : Step T) (l n : N M) :
    times T l n = plus (lo (stateAt T l n)) (T n (past T l n)) := by
  unfold times stateAt past; rw [iter_succ _ (advance_step h),advance,lo_cp]; rfl

theorem past_succ (h : Step T) (l n : N M) :
    past T l (S n) = record n (past T l n) (times T l n) := by
  rw [times_eq h]; unfold past stateAt
  rw [iter_succ _ (advance_step h),advance,hi_cp]; rfl

theorem past_at (h : Step T) (l : N M) (e : m < n) :
    look (past T l n) m = times T l m := by
  apply D.ind (r:=fun n => m < n → look (past T l n) m = times T l m) _ _ _ n e
  · have i := Num.norm (V.root M)
    exact ((Num.const _).lt i).imp (((stateN h l i).hi.look (Num.const _)).eq (Num.const _))
  · exact fun t => (lt0 _ t).elim
  intro i ih u
  rw [past_succ h,record_at _ _ _ (ltS.mp u)]
  rcases ltS.mp u with rfl|t
  · rw [ite_eq_right (ir _)]
  rw [ite_eq_left t]; exact ih t

theorem times_mono (h : Step T) (l : N M) (e : m ≤ n) :
    times T l m ≤ times T l n := by
  apply D.ind (r:=fun n => m ≤ n → times T l m ≤ times T l n) _ _ _ n e
  · have i := Num.norm (V.root M)
    exact ((Num.const _).le i).imp ((Num.const _).le (stateN h l i.s).lo)
  · rintro (rfl|t)
    · exact refl _
    · exact (lt0 _ t).elim
  intro i ih u
  rcases u with rfl|t
  · exact refl _
  rw [times_eq h l (S i)]
  exact ll (ih (ltS.mp t)) (leP _ _)

theorem times_initial (h : Step T) (l n : N M) : l ≤ times T l n := by
  apply ll _ (times_mono h l (zle n))
  rw [times_eq h,stateAt,iter_zero _ (advance_step h),lo_cp]
  exact leP _ _

end IU881.Freeze
