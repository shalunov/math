import IU632Row
import IU632Sparse

/-! Wait for a suitable matching interval before making the free move.
The already played word can have an arbitrary prefix. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.MatchGame
open Sparse Classical
universe u
variable {M : Model.{u}} {s : Fn M} {x : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {m k : Γ → N M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def Good (s : Fn M) (x : Real M) (m n : N M) :=
  m ≤ n ∧ ∀ j, lo (pool s n) < j → j < lo (pool s (S n)) →
    bit x j = bool (look (pool s (S n)) j)
def waitFor (s : Fn M) (x : Real M) (m : N M) := pick 0 (Least (Good s x m))
def offer (s : Fn M) (x : Real M) (k m : N M) :=
  move s x k (waitFor s x (plus k m))

theorem waiting (hs : Inside s) (hx : Matched (pool s) x) (m : N M) :
    Good s x m (waitFor s x m) := by
  obtain ⟨n, hn⟩ := least_exists (p:=Good s x m) (by
    unfold Good
    rw [← (pool_chain hs).internal.graph.fun_eq, ← (bitIn x).graph.fun_eq]
    fw) (hx m)
  have eq : waitFor s x m = n :=
    pick_spec hn (fun _ hv => anti (Least.le hv hn.1) (hn.le hv.1))
  rw [eq]
  exact hn.1

theorem num_wait (hs : Inside s) (x : Real M) (hm : Num A m) :
    Num A (fun t => waitFor s x (m t)) := by
  unfold waitFor
  apply Num.pick
  unfold Least Good
  rw [← (pool_chain hs).internal.graph.fun_eq, ← (bitIn x).graph.fun_eq]
  fw

theorem num_offer (hs : Inside s) (x : Real M) (hk : Num A k) (hm : Num A m) :
    Num A (fun t => offer s x (k t) (m t)) :=
  num_move hs (.const x) hk (num_wait hs x (hk.add hm))

/-- The free move and forced answer match x at every newly written
position. No restriction is placed on the preceding moves. -/
theorem fresh (hs : Inside s) (hx : Matched (pool s) x) (a k : N M) :
    let t := offer s x k (lo a)
    let b := put (put a t) (lo (s (cp k t)))
    ∀ j, lo a ≤ j → j < lo b → bit x j = bool (look b j) := by
  let n := waitFor s x (plus k (lo a))
  have ok : Good s x (plus k (lo a)) n := waiting hs hx _
  let l := length s n
  let u := tab l (bit x)
  let w := stage s (pool s n) (cp k u)
  let t := offer s x k (lo a)
  let v := lo (s (cp k t))
  have pr : Pre (put w v) (pool s (S n)) :=
    task_pre hs (ll (leP _ _) ok.1) (bound_tab x _)
  have start : lo (pool s n) < lo w := tll (grow _ _) (stage_before hs _ _).1
  have len : lo t = lo w := lo_tab _ _
  have lt : lo a < lo t := by
    rw [len]
    exact llt (ll (ll (leQ _ _) ok.1) ((pool_chain hs).size n)) start
  have e : lo (put a t) = lo w := by rw [size_put, stop, ite_eq_left lt, len]
  have e' : lo (put (put a t) v) = lo (put w v) := by
    rw [size_put, size_put]
    unfold stop
    rw [e]
  intro _ _ j low hj
  change j < lo (put (put a t) v) at hj
  have h : j < lo (put w v) := e' ▸ hj
  have tail (late : lo (pool s n) < j) : bit x j = bool (look (put w v) j) := by
    rw [pr.2 j h]
    exact ok.2 _ late (tll h pr.1)
  rw [look_put hj, e]
  rcases split_lt j (lo w) with jw|wj
  · have ht : look t j = if j < l then look u j else look w j :=
      look_tab (a:=fun i => if i < l then look u i else look w i) (graph_exists (by fw)) jw
    rw [ite_eq_left jw, look_put (w:=a) (t:=t) (e.symm ▸ jw), ite_eq_right (nlt low), ht]
    rcases split_lt j l with early|late
    · rw [ite_eq_left early, show look u j = bit x j from look_tab (bitIn x) early, bit_bool]
    · rw [ite_eq_right (nlt late), tail (Sle.mp late), look_put h, ite_eq_left jw]
  · rw [ite_eq_right (nlt wj), tail (tll start wj), look_put h, ite_eq_right (nlt wj)]

end InvariantsUniversality.Chapter6.InternalJ.MatchGame
