import HeadJoint
import IU823Play

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
abbrev HistFn := ℕ → ℕ

theorem codePush (hx : Num T x) (hy : Num T y) :
    Num T (fun t => push (x t) (y t)) :=
  hx.left.succ.pair (hy.pair hx.right)

theorem codeRun {H : HistFn} (h : Num (N Z) H) : seqCode (run H) ∈ M := by
  have i : Num (N Z) id := V.self _
  apply (graph_iff (A:=naturals Z) (B:=naturals Z) (run H)).mpr
  exact (h.comp (f:=Nat.succ) i.succ.v).get i

/-- The prescribed even moves and the full opposing strategy generate
a genuine internal play. Its odd moves depend only on finite histories. -/
def roundsAgainst (s u : HistFn) : HistFn :=
  Nat.rec (motive:=fun _ => ℕ) 0
    (fun n h => push (push h (u n)) (s (push h (u n))))

def replyAt (s u : HistFn) (n : ℕ) :=
  s (push (roundsAgainst s u n) (u n))

theorem replyRounds (s u : HistFn) :
    Rounds (roundsAgainst s u) u (replyAt s u) := ⟨rfl,fun _ => rfl⟩

theorem reply_prefix (s u v : HistFn) (n : ℕ) (h : ∀ j ≤ n, u j = v j) :
    replyAt s u n = replyAt s v n := by
  have eq (k : ℕ) (hk : k ≤ n) : roundsAgainst s u k = roundsAgainst s v k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [(replyRounds s u).next,(replyRounds s v).next]
      unfold replyAt
      rw [ih (by omega),h k (by omega)]
  unfold replyAt
  rw [eq n le_rfl,h n le_rfl]

theorem codedRounds {s : HistFn} (hs : seqCode s ∈ M)
    {u : α → HistFn} (hu : V T (fun t => seqCode (u t))) (hx : Num T x) :
    Num T (fun t => roundsAgainst s (u t) (x t)) := by
  let P := T.prod (N Z)
  have a := ((hu.up (N Z)).up (N Z)).read ((Num.last T).up (N Z))
  have p := codePush (Num.last P) a
  exact Num.iter (s:=fun t n h => push (push h (u t n)) (s (push h (u t n))))
    hx (Num.const 0) (codePush p ((V.const hs).read p))

theorem codedReply {s : HistFn} (hs : seqCode s ∈ M)
    {u : α → HistFn} (hu : V T (fun t => seqCode (u t))) (hx : Num T x) :
    Num T (fun t => replyAt s (u t) (x t)) :=
  (V.const hs).read (codePush (codedRounds hs hu hx) (hu.read hx))

def twin (r t : Tape) (n : ℕ) := bit r n + 2 * bit t n

theorem twin_lt (r t : Tape) (n : ℕ) : twin r t n < 4 := by
  unfold twin bit
  cases r n <;> cases t n <;> decide

theorem codeTwin {r t : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (ht : V T (fun a => IU1082.real (t a))) :
    V T (fun a => seqCode (twin (r a) (t a))) := by
  apply V.seq
  have i := Num.last T
  exact ((hr.up (N Z)).bit i).add ((Num.const 2).mul ((ht.up (N Z)).bit i))

theorem twinPlay {s : HistFn} (hs : seqCode s ∈ M) (r t : R M) :
    ∃ p : Moves Z, Follows s 1 p.fn ∧ paired p 0 = r ∧ paired p 1 = t ∧
      ∀ n, p (2*n+1) = replyAt s (twin r.val t.val) n := by
  let u := twin r.val t.val
  let H := roundsAgainst s u
  have hu : V (N Z) (fun _ => seqCode u) :=
    codeTwin (V.const r.property) (V.const t.property)
  have hc := codeRun (H:=H) (codedRounds hs hu (x:=id) (V.self _))
  let p : Moves Z := ⟨run H,(graph_iff (A:=naturals Z) (B:=naturals Z) _).mp hc⟩
  have h := replyRounds s u
  have ev (n : ℕ) : p (2*n) = twin r.val t.val n := by
    rw [two_mul]
    exact h.first n
  refine ⟨p,h.followII (fun _ => rfl),?_,?_,?_⟩
  · apply Subtype.ext
    funext n
    change (p (2*n)).testBit 0 = r.val n
    rw [ev,twin,bit,bit]
    cases r.val n <;> cases t.val n <;> decide
  · apply Subtype.ext
    funext n
    change (p (2*n)).testBit 1 = t.val n
    rw [ev,twin,bit,bit]
    cases r.val n <;> cases t.val n <;> decide
  · intro n
    rw [two_mul]
    exact h.second n

/-- No uniformization of the family of lists is used here. -/
theorem responseList (e : Numbering A) (a : Samples A) (f : Output A hS)
    (cnt : CountableClasses Z S) (r : R M) :
    ∃ t : R M, listsFor a f (splitReal e r) (splitReal (numIndex Z) t) := by
  obtain ⟨u,hu⟩ := totalLists a f cnt (splitReal e r)
  obtain ⟨t,ht⟩ := split_onto (numIndex Z) u
  exact ⟨t,ht.symm ▸ hu⟩

end InternalRHead
