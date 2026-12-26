import HeadBanSchedule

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

theorem faceBans (Z : TransitiveZF M) {s q : HistFn} (hs : seqCode s ∈ M)
    (hq : seqCode q ∈ M) :
    ∃ p : Moves Z, Follows s 0 p.fn ∧ ∀ n, p (2*n+1) = q n := by
  let H : HistFn := Nat.rec (motive:=fun _ => ℕ) 0 (fun n h => push (push h (s h)) (q n))
  have i : Num (N Z) id := V.self _
  have n := (Num.last (N Z)).up (N Z)
  have h := Num.last ((N Z).prod (N Z))
  have hc : Num (N Z) H := Num.iter (s:=fun _ n h => push (push h (s h)) (q n))
    i (Num.const 0) (codePush (codePush h ((V.const hs).read h)) ((V.const hq).read n))
  let p : Moves Z := ⟨run H,(graph_iff (A:=naturals Z) (B:=naturals Z) _).mp (codeRun hc)⟩
  have v : Rounds H (fun n => s (H n)) q := ⟨rfl,fun _ => rfl⟩
  exact ⟨p,v.followI (fun _ => rfl),fun n => by rw [two_mul]; exact v.second n⟩

def Reach (Z : TransitiveZF M) (s : HistFn) (x : R M) :=
  ∃ p : Moves Z, Follows s 0 p.fn ∧ paired p 0 = x

/-- A bound on outer measure using only open tests whose exhaustions
belong to the model. No use of the ambient measure of the trace. -/
theorem reach_escapes {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (hs : seqCode s ∈ M) {B : U} {b : ℕ}
    (win : ∀ p : Moves Z, Follows s 0 p.fn → fairWin e a f B b p)
    (E : Exhaustion Z) (cost : fairHaar E.domain ≤ ((2 : ℝ≥0∞)^(exponent b 0))⁻¹) :
    ∃ x : R M, Reach Z s x ∧ x.val ∉ E.domain := by
  obtain ⟨q,hq,sub⟩ := E.schedule b cost
  obtain ⟨p,hp,t⟩ := faceBans Z hs hq
  refine ⟨paired p 0,⟨p,hp,rfl⟩,fun bad => ?_⟩
  obtain ⟨j,hj⟩ := sub _ bad
  have g := (win p hp).2.1 j
  rw [t] at g
  exact g hj

theorem codeTab {p : α → HistFn} (hp : V T (fun a => seqCode (p a))) (hn : Num T x) :
    Num T (fun a => tab (x a) (p a)) := by
  have i := (Num.last T).up (N Z)
  have u := ((hp.up (N Z)).up (N Z)).read i
  exact Num.iter (s:=fun a n h => push h (p a n)) hn (Num.const 0) (codePush (Num.last _) u)

theorem codeFollow {p : α → HistFn} {s : HistFn} (hs : seqCode s ∈ M)
    (hp : V T (fun a => seqCode (p a))) : D T (fun a => Follows s 0 (p a)) := by
  have n := Num.last T
  have k := n.add n
  have u := hp.up (N Z)
  have v := ((V.const hs).read (codeTab u k)).eq (u.read k)
  apply (D.each (N Z) v).congr
  intro a
  constructor
  · intro h i hi
    obtain ⟨n,rfl⟩ : ∃ n, i = n+n := ⟨i/2,by omega⟩
    exact h n
  · exact fun h n => h _ (by omega)

def Viable (Z : TransitiveZF M) (s : HistFn) (r : R M) (n h : ℕ) :=
  ∃ p : Moves Z, Follows s 0 p.fn ∧ paired p 0 = r ∧ tab n p.fn = h

theorem codeViable {s : HistFn} (hs : seqCode s ∈ M) {r : α → R M}
    (hr : V T (fun a => IU1082.real (r a).val)) (hn : Num T x) (hh : Num T y) :
    D T (fun a => Viable Z s (r a) (x a) (y a)) := by
  let G := (Games Z).toBox
  have p : V (T.prod G) (fun t => seqCode t.2.fn) := V.snd T G
  have f := codeFollow hs p
  have bit := paired_code (p:=Prod.snd) p 0
  have e := (bit.eq (hr.up G)).congr (q:=fun t : α × Moves Z => paired t.2 0 = r t.1)
    fun t => (reals Z).inj.eq_iff (a:=paired t.2 0) (b:=r t.1)
  exact D.some G (f.and (e.and ((codeTab p (hn.up G)).eq (hh.up G))))

theorem codeReach {s : HistFn} (hs : seqCode s ∈ M) (Z : TransitiveZF M) :
    D (Box.real Z) (Reach Z s) := by
  have v := codeViable hs (r:=id) (V.self (Box.real Z)) (Num.const 0) (Num.const 0)
  exact v.congr fun _ => ⟨fun ⟨p,a,b,_⟩ => ⟨p,a,b⟩,fun ⟨p,a,b⟩ => ⟨p,a,b,rfl⟩⟩

end InternalRHead
