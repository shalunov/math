import HeadReachable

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

def firstMove (Z : TransitiveZF M) (s : HistFn) (r : R M) (n h : ℕ) :=
  least fun m => Viable Z s r (n+1) (push h m)

def pathTo (Z : TransitiveZF M) (s : HistFn) (r : R M) : HistFn :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun n h => push h (firstMove Z s r n h))

def choosePlay (Z : TransitiveZF M) (s : HistFn) (r : R M) (n : ℕ) :=
  firstMove Z s r n (pathTo Z s r n)

theorem codeFirst {s : HistFn} (hs : seqCode s ∈ M) {r : α → R M}
    (hr : V T (fun a => IU1082.real (r a).val)) (hn : Num T x) (hh : Num T y) :
    Num T (fun a => firstMove Z s (r a) (x a) (y a)) :=
  codedLeast (p:=fun a m => Viable Z s (r a) (x a+1) (push (y a) m))
    (codeViable hs (r:=fun t : α × ℕ => r t.1) (hr.up (N Z)) (hn.succ.up (N Z))
      (codePush (hh.up (N Z)) (Num.last T)))

theorem codePath {s : HistFn} (hs : seqCode s ∈ M) {r : α → R M}
    (hr : V T (fun a => IU1082.real (r a).val)) (hn : Num T x) :
    Num T (fun a => pathTo Z s (r a) (x a)) := by
  have j := (Num.last T).up (N Z)
  have h := Num.last (T.prod (N Z))
  have m := codeFirst hs (r:=fun t : (α × ℕ) × ℕ => r t.1.1)
    ((hr.up (N Z)).up (N Z)) j h
  exact Num.iter (s:=fun a n k => push k (firstMove Z s (r a) n k)) hn (Num.const 0)
    (codePush h m)

theorem codeChosen (Z : TransitiveZF M) {s : HistFn} (hs : seqCode s ∈ M) :
    V (Box.real Z) (fun r => seqCode (choosePlay Z s r)) := by
  have i := Num.last (Box.real Z)
  have r := V.fst (Box.real Z) (N Z)
  have h := codePath hs (r:=Prod.fst) r i
  exact V.seq (x:=choosePlay Z s) (codeFirst hs (r:=Prod.fst) r i h)

theorem viable_path {s : HistFn} {r : R M} (h : Reach Z s r) (n : ℕ) :
    Viable Z s r n (tab n (choosePlay Z s r)) := by
  have eq (i : ℕ) : tab i (choosePlay Z s r) = pathTo Z s r i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change push (tab i (choosePlay Z s r)) (choosePlay Z s r i) = _
      rw [ih]
      rfl
  rw [eq]
  induction n with
  | zero =>
    obtain ⟨p,hp,hr⟩ := h
    exact ⟨p,hp,hr,rfl⟩
  | succ n ih =>
    obtain ⟨p,hp,hr,e⟩ := ih
    have ex : ∃ m, Viable Z s r (n+1) (push (pathTo Z s r n) m) :=
      ⟨p n,p,hp,hr,by rw [← e]; rfl⟩
    exact least_spec ex

theorem chosen_works {s : HistFn} {r : R M} (h : Reach Z s r) :
    Follows s 0 (choosePlay Z s r) ∧ sampleTape (choosePlay Z s r) = r.val := by
  let q := choosePlay Z s r
  have pre (n : ℕ) :
      ∃ p : Moves Z, Follows s 0 p.fn ∧ paired p 0 = r ∧ p n = q n ∧ tab n p.fn = tab n q := by
    obtain ⟨p,hp,hr,e⟩ := viable_path h (n+1)
    have same (i : ℕ) (hi : i < n+1) : p i = q i :=
      (get_tab p.fn hi).symm.trans ((congrArg (fun w => get w i) e).trans (get_tab q hi))
    refine ⟨p,hp,hr,same n (by omega),?_⟩
    have init (k : ℕ) (hk : k ≤ n) : tab k p.fn = tab k q := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change push (tab k p.fn) (p k) = push (tab k q) (q k)
        rw [ih (by omega),same _ (by omega)]
    exact init n le_rfl
  constructor
  · intro n hn
    obtain ⟨p,hp,_,e,t⟩ := pre n
    exact (congrArg s t.symm).trans ((hp n hn).trans e)
  · funext n
    obtain ⟨p,_,hr,e,_⟩ := pre (2*n)
    exact (congrArg (fun l : ℕ => l.testBit 0) e.symm).trans
      (congrArg (fun x : R M => x.val n) hr)

/-- This is outer positivity relative to all internal open exhaustions.
It is deliberately not the ambient measure of a subset of the reals of M. -/
def Thick (Z : TransitiveZF M) (d : ℕ) (P : R M → Prop) :=
  ∀ E : Exhaustion Z, fairHaar E.domain ≤ ((2 : ℝ≥0∞)^d)⁻¹ →
    ∃ r : R M, P r ∧ r.val ∉ E.domain

theorem fair_lists {e : Numbering A} {a : Samples A} {f : Output A hS}
    {B : U} {b : ℕ} (h : FairStrategy e a f B b) :
    ∃ P : R M → Prop, D (Box.real Z) P ∧ Thick Z (exponent b 0) P ∧
      ∃ u : MapM (reals Z) (maps (naturals Z) (reals Z)), ∀ r : R M, P r →
        IU1082.real r.val ∈ B ∧ listsFor a f (splitReal e r) (u r) := by
  obtain ⟨s,hs,win⟩ := h
  have ch := codeChosen Z hs
  let p : R M → Moves Z := fun r =>
    ⟨choosePlay Z s r,(graph_iff (A:=naturals Z) (B:=naturals Z) _).mp (ch.memM r)⟩
  have bit := paired_code (p:=p) ch 1
  have code := (splitCode (numIndex Z)).choose_spec.1.comp (r:=fun r => paired (p r) 1) bit
  refine ⟨Reach Z s,codeReach hs Z,reach_escapes hs win,
    ⟨fun r => splitReal (numIndex Z) (paired (p r) 1),code⟩,fun r hr => ?_⟩
  obtain ⟨follow,eq⟩ := chosen_works hr
  obtain ⟨inside,_,list⟩ := win (p r) follow
  have er : paired (p r) 0 = r := Subtype.ext eq
  rw [er] at list
  exact ⟨(show sampleTape (p r).fn = r.val from eq) ▸ inside,list⟩

end InternalRHead
