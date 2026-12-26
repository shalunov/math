import HeadDescent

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

theorem div2 (hx : Num T x) : Num T (fun t => x t / 2) := by
  apply Num.of_def
  have j := Num.last T
  have d := j.add j
  exact ((d.le (hx.up _)).and ((hx.up _).lt d.succ.succ)).congr fun _ => by omega

theorem testCode (hx : Num T x) (hy : Num T y) :
    D T (fun t => Nat.testBit (x t) (y t) = true) := by
  have u := Num.iter (s:=fun _ _ m => m / 2) hy hx (div2 (Num.last _))
  have p := u.eq ((div2 u).add (div2 u)).succ
  apply p.congr
  intro a
  let b := fun (m : ℕ) => Nat.rec (motive:=fun _ => ℕ) (x a) (fun _ i => i/2) m
  have eq (m j : ℕ) : (b m).testBit j = (x a).testBit (j+m) := by
    induction m generalizing j with
    | zero => rfl
    | succ m hi =>
      change (b m / 2).testBit j = _
      rw [Nat.testBit_div_two,hi,show j+1+m=j+(m+1) by omega]
  have e := eq (y a) 0
  rw [Nat.zero_add] at e
  rw [← e,Nat.testBit_zero,decide_eq_true_iff]
  change b (y a) = b (y a) / 2 + b (y a) / 2 + 1 ↔ _
  omega

theorem mask (f : ℕ → Bool) (k : ℕ) : ∃ n : ℕ, ∀ j < k, n.testBit j = f j := by
  induction k with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨if f k then n ||| 2^k else n &&& (2^k-1),?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · cases f k
      · simp [lt,h _ lt]
      · simp [lt.ne',h _ lt]
    · cases f j <;> simp

/-- A varying array whose bit predicate is coded has its whole graph in M. -/
theorem makeSamples (A : SortM Z I) (x : α → I → Tape)
    (h : D ((T.prod A.toBox).prod (N Z)) (fun t => x t.1.1 t.1.2 t.2 = true)) :
    ∃ r : α → Samples A, V T (fun a => (maps A (reals Z)).c (r a)) ∧
      ∀ a, arr (r a) = x a := by
  have hv := V.real (x:=fun t : α × I => x t.1 t.2) h
  let r : α → Samples A := fun a => ⟨fun i => ⟨x a i,hv.memM (a,i)⟩,
    hv.comp (r:=fun i => (a,i)) ((V.const (T.mem a)).pairing (V.self A.toBox))⟩
  exact ⟨r,curryM (T:=T) (f:=r) hv,fun _ => rfl⟩

def patch (e : Numbering A) (n : ℕ) (i : I) (j : ℕ) :=
  n.testBit (Nat.pair (e.num i) j)

theorem patches (e : Numbering A) :
    ∃ r : ℕ → Samples A, V (N Z) (fun n => (maps A (reals Z)).c (r n)) ∧
      ∀ n, arr (r n) = patch e n := by
  apply makeSamples
  have k : Num (N Z) id := V.self (N Z)
  have i := e.code.comp (f:=Prod.snd) (V.snd (N Z) A.toBox)
  exact testCode ((k.up A.toBox).up (N Z)) ((i.up (N Z)).pair (Num.last _))

def centre (e : Numbering A) := (patches e).choose

theorem codedCentre (e : Numbering A) (hx : Num T x) :
    V T (fun t => (maps A (reals Z)).c (centre e (x t))) :=
  (patches e).choose_spec.1.comp (r:=x) hx.v

theorem approxCentre (e : Numbering A) (r : I → Tape) (k : ℕ) :
    ∃ n, r ∈ cylinder e k (centre e n) := by
  let f := Function.extend e.num r (fun _ => fun _ => false)
  obtain ⟨n,h⟩ := mask (fun m => f m.unpair.1 m.unpair.2) (Nat.pair k k)
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [centre,(patches e).choose_spec.2]
  have lt := (Nat.pair_lt_pair_left j hi).trans (Nat.pair_lt_pair_right k hj)
  rw [patch,h _ lt,Nat.unpair_pair]
  exact congrFun (e.inj.extend_apply r _ i).symm j

def lengthAt (n : ℕ) := n.unpair.1
def pt (e : Numbering A) (n : ℕ) := centre e n.unpair.2
def Extends (e : Numbering A) (i j : ℕ) :=
  lengthAt i < lengthAt j ∧ arr (pt e j) ∈ cylinder e (lengthAt i) (pt e i)

theorem codedExtends (e : Numbering A) (hx : Num T x) (hy : Num T y) :
    D T (fun a => Extends e (x a) (y a)) :=
  (hx.left.lt hy.left).and (codedCylinder e
    (r:=fun a => pt e (y a)) (s:=fun a => pt e (x a))
    (codedCentre e hy.right) (codedCentre e hx.right) hx.left)

theorem through {e : Numbering A} {a b : Samples A} {u : I → Tape} {k l : ℕ}
    (h : k ≤ l) (ha : arr b ∈ cylinder e k a) (hb : u ∈ cylinder e l b) :
    u ∈ cylinder e k a :=
  fun i hi j hj => (hb i (lt_of_lt_of_le hi h) j (lt_of_lt_of_le hj h)).trans (ha i hi j hj)

end InternalRHead
