import H8111Closed

/-! Typed answer certificates and local transition rules, including the return to the original tree on a failed challenge. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


theorem failure_misses (r : Pruned T R) (e : Failure T U R f Q)
    (v : Body T Q p) : ¬ M.mem p U := by
  obtain ⟨g,a,_,u,rfl⟩ := e
  exact u p v.1 ((body_res (r.sub _ a) _ _).mp v).2

theorem exclusive (ac : Brief824.Relative.choice M.toSets) (r : Pruned T R)
    (e : Failure T U R f Q) (a : Success T U R f Q) : False := by
  obtain ⟨_,p⟩ := a.1.1.branch ac
  exact failure_misses r e p (a.2 _ p)

def Retains (T : Tree M) (f Q : M.obj) :=
  Pruned T Q ∧ M.mem f Q ∧ M.sub Q (residual T T.nodes f)

theorem retainsD (T : Tree M) (v : V C a) (w : V C b) :
    D C (fun t => Retains T (a t) (b t)) :=
  (prunedD T w).and ((v.mem w).and (Reach.subD w (resD T (V.const _) v)))

theorem second_retains (r : Pruned T R) (a : Second T f R Q) : Retains T f Q := by
  refine ⟨a.1,a.2.1,fun g t => ?_⟩
  obtain ⟨u,v⟩ := (mem_res _ _ _ _).mp (a.2.2.1 _ t)
  exact (mem_res _ _ _ _).mpr ⟨r.sub g u,v⟩

theorem answer_retains (r : Pruned T R) (v : M.mem f R) (a : Answer T U R f Q) :
    Retains T f Q := by
  rcases a with ⟨g,u,d,_,rfl⟩|e
  · have w := r.sub _ u
    refine ⟨(full_pruned T).res w,(mem_res _ _ _ _).mpr ⟨r.sub _ v,.inr d⟩,?_⟩
    have l := res_nested (R:=T.nodes) (fun _ h => h) w d
    rw [← l]
    exact res_sub _ _ _
  exact second_retains r e.1

def ask (k : N M) := ev k
def reply (k : N M) := S (ev k)
def finish (k : N M) := S (S (ev k))

theorem earlier (k : N M) : ask k < reply k := next _
theorem later (k : N M) : reply k < finish k := next _
theorem ask_turn (k : N M) : Turn True (ask k) := (turn_even _ _).mpr trivial
theorem reply_turn (k : N M) : Turn False (reply k) := (turn_odd _ _).mpr id

def Rule (T : Tree M) (U : M.obj) (k n : N M) (R f Q : M.obj) :=
  M.mem f R ∧
    (n = ask k → Second T f R Q) ∧
    (n = reply k → Answer T U R f Q) ∧
    (n ≠ ask k → n ≠ reply k → Q = residual T R f)

theorem ruleD (T : Tree M) (U : M.obj) (k : N M) (e : Num C i)
    (w : V C a) (v : V C b) (u : V C c) :
    D C (fun t => Rule T U k (i t) (a t) (b t) (c t)) :=
  let l := e.eq (Num.const (ask k))
  let d := e.eq (Num.const (reply k))
  (v.mem w).and ((l.imp (secondD T v w u)).and
    ((d.imp (answerD T U w v u)).and (l.neg.imp (d.neg.imp (u.eq (resD T w v))))))

theorem rule_ask (T : Tree M) (U : M.obj) (k : N M) (R f Q : M.obj) :
    Rule T U k (ask k) R f Q ↔ M.mem f R ∧ Second T f R Q :=
  ⟨fun a => ⟨a.1,a.2.1 rfl⟩,fun a =>
    ⟨a.1,fun _ => a.2,fun t => (ne_of_lt (earlier k) t).elim,fun h => (h rfl).elim⟩⟩

theorem rule_reply (T : Tree M) (U : M.obj) (k : N M) (R f Q : M.obj) :
    Rule T U k (reply k) R f Q ↔ M.mem f R ∧ Answer T U R f Q :=
  ⟨fun a => ⟨a.1,a.2.2.1 rfl⟩,fun a =>
    ⟨a.1,fun t => (ne_of_lt (earlier k) t.symm).elim,fun _ => a.2,
      fun _ h => (h rfl).elim⟩⟩

theorem rule_plain (l : n ≠ ask k) (b : n ≠ reply k) :
    Rule T U k n R f Q ↔ M.mem f R ∧ Q = residual T R f :=
  ⟨fun a => ⟨a.1,a.2.2.2 l b⟩,fun a =>
    ⟨a.1,fun t => (l t).elim,fun t => (b t).elim,fun _ _ => a.2⟩⟩

theorem rule_retains (r : Pruned T R) (d : Rule T U k n R f Q) :
    Retains T f Q := by
  by_cases e : n = ask k
  · exact second_retains r (d.2.1 e)
  by_cases t : n = reply k
  · exact answer_retains r d.1 (d.2.2.1 t)
  rw [d.2.2.2 e t]
  exact second_retains r (full_second r d.1)

theorem rule_exists (c : ClosedPayoff T U) (k n : N M) (r : Pruned T R) (e : M.mem f R) :
    ∃ Q, Rule T U k n R f Q := by
  by_cases t : n = ask k
  · subst n
    exact ⟨_,(rule_ask _ _ _ _ _ _).mpr ⟨e,full_second r e⟩⟩
  by_cases l : n = reply k
  · subst n
    obtain ⟨Q,b⟩ := answer_exists c r e
    exact ⟨_,(rule_reply _ _ _ _ _ _).mpr ⟨e,b⟩⟩
  exact ⟨_,(rule_plain t l).mpr ⟨e,rfl⟩⟩

end IU8111DC.TreeGame.Challenge
