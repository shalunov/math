import S8111Setup

/-! Definable disjoint phases after the first reply. Only the first missing cut must remain in Q after commitment. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Safe (T : Tree M) (k : N M) (Q X h : M.obj) :=
  M.mem h Q ∧ Positive.Clear T k X h

def Pending (T : Tree M) (P : M.obj) (k : N M) (Q X h : M.obj) :=
  M.mem h Q ∧ M.mem h X ∧ ¬Negative.Available T P k h

def Locked (T : Tree M) (P : M.obj) (k : N M) (Q h : M.obj) :=
  Negative.Available T P k h ∧ M.mem (Negative.witness T P k h) Q

def Good (T : Tree M) (P : M.obj) (k : N M) (f Q X h : M.obj) :=
  M.mem h T.nodes ∧ Below T f h ∧ finish k ≤ depth T h ∧
  (Safe T k Q X h ∨ Pending T P k Q X h ∨ Locked T P k Q h)

theorem availableD (T : Tree M) (P : M.obj) (k : N M) (r : V C u) :
    D C (fun j => Negative.Available T P k (u j)) := by
  apply D.exN
  exact Negative.candidateD T P k r.up (Num.norm (V.last C))

theorem goodD (T : Tree M) (P : M.obj) (k : N M) (f Q X : M.obj) (r : V C u) :
    D C (fun j => Good T P k f Q X (u j)) :=
  let q := r.mem (V.const Q)
  let b := availableD T P k r
  (r.mem (V.const T.nodes)).and ((belowD T (V.const f) r).and
    (((Num.const (finish k)).le (depthD T r)).and
      ((q.and (Positive.clearD T k X r)).or
        ((q.and ((r.mem (V.const X)).and b.neg)).or
          (b.and ((Negative.witnessD T P k r).mem (V.const Q)))))))

theorem hit_iff (v : M.mem h T.nodes) (l : finish k ≤ depth T h) :
    Negative.Available T P k h ↔ M.mem h (missing T P) := by
  constructor
  · rintro ⟨i,_,u,w⟩
    exact persist v (initial v u) w
  intro e
  exact ⟨_,l,refl _,by rw [(finite_node (T:=T) v).cut_self]; exact e⟩

theorem Safe.out (u : Safe T k Q X h) (q : Pruned T Q) (l : finish k ≤ depth T h) :
    ¬M.mem h X := u.2.out (q.sub _ u.1) (ll (le_of_lt (later k)) l)

theorem Safe.no_hit (u : Safe T k Q X h) (r : Positive.Region T P Q B F X G)
    (l : finish k ≤ depth T h) : ¬Negative.Available T P k h :=
  fun a => u.out r.tree l (r.hit u.1 ((hit_iff (r.tree.sub _ u.1) l).mp a))

theorem Pending.entered (u : Pending T P k Q X h) (q : Pruned T Q)
    (l : finish k ≤ depth T h) : ¬Positive.Clear T k X h :=
  fun e => e.out (q.sub _ u.1) (ll (le_of_lt (later k)) l) u.2.1

theorem Good.exact (v : Good T P k f Q X h) (r : Positive.Region T P Q B F X G) :
    (Safe T k Q X h ↔ ¬Negative.Available T P k h ∧ Positive.Clear T k X h) ∧
    (Pending T P k Q X h ↔ ¬Negative.Available T P k h ∧ ¬Positive.Clear T k X h) ∧
    (Locked T P k Q h ↔ Negative.Available T P k h) := by
  obtain ⟨_,_,l,u⟩ := v
  refine ⟨⟨fun t => ⟨t.no_hit r l,t.2⟩,?_⟩,⟨fun t => ⟨t.2.2,t.entered r.tree l⟩,?_⟩,
    ⟨And.left,?_⟩⟩
  · intro e
    exact u.resolve_right (fun j => j.elim (fun p => p.entered r.tree l e.2) (fun b => e.1 b.1))
  · intro e
    exact (u.resolve_left (fun p => e.2 p.2)).resolve_right (fun b => e.1 b.1)
  intro e
  exact (u.resolve_left (fun p => p.no_hit r l e)).resolve_left (fun p => p.2.2 e)

theorem classify (q : Pruned T Q) (v : M.mem h Q)
    (t : Positive.Clear T k X h ∨ M.mem h X) :
    Safe T k Q X h ∨ Pending T P k Q X h ∨ Locked T P k Q h := by
  by_cases u : Negative.Available T P k h
  · exact .inr (.inr ⟨u,q.closed _ v _ (Negative.first_spec u).1.2.1⟩)
  exact t.elim (fun j => .inl ⟨v,j⟩) (fun j => .inr (.inl ⟨v,j,u⟩))

end IU8111DC.TreeGame.Challenge.Phase
