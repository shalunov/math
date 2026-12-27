import Z8111Result

/-! Least missing cut at or after finish, computed in the model. The input includes a finite witness. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Candidate (T : Tree M) (P : M.obj) (k : N M) (h : M.obj) (i : N M) :=
  finish k ≤ i ∧ i ≤ depth T h ∧ M.mem (cut h i) (missing T P)

def Available (T : Tree M) (P : M.obj) (k : N M) (h : M.obj) :=
  ∃ i : N M, Candidate T P k h i

def first (T : Tree M) (P : M.obj) (k : N M) (h : M.obj) :=
  pick (0 : N M) (Machine.Smallest (Candidate T P k h))

def witness (T : Tree M) (P : M.obj) (k : N M) (h : M.obj) :=
  cut h (first T P k h)

theorem candidateD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) (l : Num C i) :
    D C (fun t => Candidate T P k (u t) (i t)) :=
  ((Num.const (finish k)).le l).and ((l.le (depthD T a)).and
    ((cutD a l).mem (V.const (missing T P))))

theorem firstD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) :
    Num C (fun t => first T P k (u t)) := by
  apply Num.pick (r:=fun t => Machine.Smallest (Candidate T P k (u t)))
  let j := Num.norm (V.last C)
  apply D.and (candidateD T P k a.up j)
  apply D.allN
  let n := Num.norm (V.last C.up)
  exact (n.lt j.up).imp (candidateD T P k a.up.up n).neg

theorem witnessD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) :
    V C (fun t => witness T P k (u t)) := cutD a (firstD T P k a)

theorem first_spec (d : Available T P k h) :
    Machine.Smallest (Candidate T P k h) (first T P k h) := by
  obtain ⟨i,h'⟩ := Machine.least (P:=Candidate T P k h)
    (candidateD T P k (V.const h) (Num.norm (V.root M))) d
  rw [first,pick_spec h' (fun _ b => b.eq h')]
  exact h'

theorem first_iff (d : Available T P k h) (i : N M) :
    first T P k h = i ↔ finish k ≤ i ∧ i ≤ depth T h ∧
      M.mem (cut h i) (missing T P) ∧
      ∀ j : N M, finish k ≤ j → j < i → ¬ M.mem (cut h j) (missing T P) := by
  constructor
  · rintro rfl
    obtain ⟨⟨l,u,b⟩,a⟩ := first_spec d
    exact ⟨l,u,b,fun j v w r => a j w ⟨v,le_of_lt (tll w u),r⟩⟩
  rintro ⟨l,u,b,a⟩
  exact (first_spec d).eq ⟨⟨l,u,b⟩,fun j v t => a j t.1 v t.2.2⟩

theorem least_le (a : Candidate T P k h m) : first T P k h ≤ m :=
  (total _ _).resolve_right (fun l => (first_spec (T:=T) (P:=P) (k:=k) (h:=h) ⟨m,a⟩).2 _ l a)

theorem witness_spec (a : M.mem h T.nodes) (v : Available T P k h) :
    depth T (witness T P k h) = first T P k h ∧
    Below T (witness T P k h) h ∧ M.mem (witness T P k h) (missing T P) :=
  let e := (first_spec v).1
  ⟨dcut a e.2.1,initial a e.2.1,e.2.2⟩

end IU8111DC.TreeGame.Challenge.Negative
