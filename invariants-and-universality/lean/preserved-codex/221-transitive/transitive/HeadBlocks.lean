import HeadFairSide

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

def width (h : ℕ) := startAt (get h) (size h)
def readTape (p : HistFn) : Tape := fun k => decide (readBit p k)
def prefixOf (h : ℕ) : Tape := readTape (get h)
def Fits (h : ℕ) (r : Tape) := ∀ j < width h, r j = prefixOf h j
def tag (m : ℕ) := m.unpair.2.unpair.2.testBit 0

theorem start_agree {p q : HistFn} {n : ℕ} (h : ∀ i < n, p i = q i) :
    startAt p n = startAt q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change startAt p n + len p n = startAt q n + len q n
    rw [ih (fun i hi => h i (by omega)),len,len,h n (by omega)]

theorem read_below {p : HistFn} {n k : ℕ} (hk : k < startAt p n) :
    readBit p k ↔ ∃ i < n, ∃ j : ℕ, startAt p i + j = k ∧ j < len p i ∧
      (p i).unpair.2.unpair.1.testBit j = true := by
  constructor
  · rintro ⟨i,j,rfl,t⟩
    refine ⟨i,?_,j,rfl,t⟩
    exact lt_of_not_ge fun hn => hk.not_ge
      (((start_strict p).monotone hn).trans (Nat.le_add_right _ _))
  · rintro ⟨i,_,j,t⟩
    exact ⟨i,j,t⟩

theorem read_agree {p q : HistFn} {n k : ℕ} (h : ∀ i < n, p i = q i)
    (hk : k < startAt p n) : readTape p k = readTape q k := by
  have hq : k < startAt q n := start_agree h ▸ hk
  unfold readTape
  apply decide_eq_decide.mpr
  rw [read_below hk,read_below hq]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [start_agree (p:=p) (q:=q) (n:=i) (fun j hj => h j (hj.trans hi)),len,len,h i hi]

theorem width_push (h m : ℕ) : width (push h m) = width h + (m.unpair.1 + 1) := by
  unfold width
  rw [size_push]
  change startAt (get (push h m)) (size h) + len (get (push h m)) (size h) = _
  rw [start_agree (p:=get (push h m)) (q:=get h) (fun _ hi => get_push_lt h m hi),len,get_push]

theorem prefix_push (h m : ℕ) : Fits h (prefixOf (push h m)) := by
  intro j hj
  exact (read_agree (p:=get h) (q:=get (push h m))
    (fun _ hi => (get_push_lt h m hi).symm) hj).symm

theorem fresh_push (h m j : ℕ) (hj : j < m.unpair.1 + 1) :
    prefixOf (push h m) (width h+j) = m.unpair.2.unpair.1.testBit j := by
  have e := start_agree (n:=size h) (p:=get (push h m)) (q:=get h)
    (fun _ hi => get_push_lt h m hi)
  have u := in_block (get (push h m)) (size h) j (by rwa [len,get_push])
  rw [e,get_push] at u
  unfold prefixOf readTape width
  rw [u]
  simp

/-- Any finite continuation and either answer bit can be played. -/
theorem extend_block (h k : ℕ) (x : Tape) (hx : Fits h x) (b : Bool) :
    ∃ m, tag m = b ∧ k < width (push h m) ∧ Fits (push h m) x := by
  obtain ⟨v,hv⟩ := mask (fun i => x (width h+i)) (k+1)
  let m := Nat.pair k (Nat.pair v b.toNat)
  have e : m.unpair.1 = k := by simp [m]
  refine ⟨m,by cases b <;> simp [tag,m],by rw [width_push,e]; omega,?_⟩
  intro j hj
  rw [width_push,e] at hj
  by_cases small : j < width h
  · exact (hx j small).trans (prefix_push h m j small).symm
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    have hi : i < k+1 := by omega
    rw [fresh_push _ _ _ (by rwa [e])]
    simpa only [m,Nat.unpair_pair] using (hv i hi).symm

theorem codeWidth (hx : Num T x) : Num T (fun a => width (x a)) := by
  have i := (Num.last T).up (N Z)
  have g := ((hx.up (N Z)).up (N Z)).get i
  exact Num.iter (s:=fun a n l => l + len (get (x a)) n) hx.left (Num.const 0)
    ((Num.last _).add g.left.succ)

theorem codePrefix (hx : Num T x) (hy : Num T y) :
    D T (fun a => prefixOf (x a) (y a) = true) := by
  have v := V.seq (x:=fun a => get (x a)) ((hx.up (N Z)).get (Num.last T))
  let p : α → Moves Z := fun a =>
    ⟨get (x a),(graph_iff (A:=naturals Z) (B:=naturals Z) _).mp (v.memM a)⟩
  exact (codeBit (p:=p) v hy).congr fun _ => decide_eq_true_iff.symm

theorem codeFits {r : α → Tape} (hx : Num T x)
    (hr : V T (fun a => IU1082.real (r a))) :
    D T (fun a => Fits (x a) (r a)) := by
  have j := Num.last T
  have lt := j.lt ((codeWidth hx).up (N Z))
  have eq := (j.v.mem (hr.up (N Z))).iff (codePrefix (hx.up (N Z)) j)
  apply D.each (N Z) (lt.imp (eq.congr (q:=fun a => r a.1 a.2 = prefixOf (x a.1) a.2) ?_))
  intro a
  rw [IU1082.mem_real]
  cases r a.1 a.2 <;> cases prefixOf (x a.1) a.2 <;> decide

end InternalRHead
