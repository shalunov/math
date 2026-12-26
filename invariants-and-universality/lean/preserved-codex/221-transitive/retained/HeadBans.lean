import HeadBoundary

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
open MeasureTheory Set
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)

/-- A ban of budget 2^(-d) specifies up to 2^l words of length d+l.
Each row of the mask starts with a flag for a nonblank word. -/
def word (b j i : ℕ) : Bool :=
  b.unpair.2.testBit (Nat.pair j (i+1))

def banned (d b : ℕ) (x : Tape) :=
  ∃ j : ℕ, j < 2^b.unpair.1 ∧ b.unpair.2.testBit (Nat.pair j 0) = true ∧
    ∀ i < d + b.unpair.1, x i = word b j i

theorem ban_cost (d b : ℕ) : fairHaar {x | banned d b x} ≤ ((2 : ℝ≥0∞)^d)⁻¹ := by
  let l := b.unpair.1
  let C := fun j : Fin (2^l) => {x : Tape | ∀ i : Fin (d+l), x i.val = word b j.val i.val}
  have sub : {x | banned d b x} ⊆ ⋃ j, C j := by
    rintro x ⟨j,hj,_,h⟩
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,fun i => h _ i.isLt⟩
  have m (j : Fin (2^l)) : fairHaar (C j) = ((2 : ℝ≥0∞)^(d+l))⁻¹ :=
    ClassHitTests.originalFairPrefix844 _ (fun i => word b j.val i.val)
  refine le_trans (measure_mono sub) ((measure_iUnion_le C).trans ?_)
  simp only [tsum_fintype,m,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add, mul_comm ((2:ℝ≥0∞)^d), ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by finiteness), one_mul]

theorem numPow (h : Num T x) : Num T (fun a => 2 ^ x a) :=
  (Num.iter (s:=fun _ _ m => m*2) h (Num.const 1)
    ((Num.last _).mul (Num.const 2))).congr (by
      intro a
      induction x a with
      | zero => rfl
      | succ n ih => rw [pow_succ,← ih])

theorem codeBan {z : α → R M} (hd : Num T x) (hb : Num T y)
    (hz : V T (fun t => IU1082.real (z t).val)) :
    D T (fun t => banned (x t) (y t) (z t).val) := by
  let P := T.prod (N Z)
  have j := Num.last T
  have i := Num.last P
  have lt := j.lt ((numPow hb.left).up (N Z))
  have flag := testCode (hb.right.up (N Z)) (j.pair (Num.const 0))
  have size := i.lt (((hd.add hb.left).up (N Z)).up (N Z))
  have bit := testCode ((hb.right.up (N Z)).up (N Z)) ((j.up (N Z)).pair i.succ)
  have raw := i.v.mem ((hz.up (N Z)).up (N Z))
  have eq : D (P.prod (N Z)) (fun t => (z t.1.1).val t.2 = word (y t.1.1) t.1.2 t.2) := by
    apply (raw.iff bit).congr
    intro t
    change (nat t.2 ∈ IU1082.real (z t.1.1).val ↔ word (y t.1.1) t.1.2 t.2 = true) ↔ _
    rw [IU1082.mem_real]
    cases (z t.1.1).val t.2 <;> cases word (y t.1.1) t.1.2 t.2 <;> decide
  exact D.some (N Z) (lt.and (flag.and (D.each (N Z) (size.imp eq))))

/-- Weighting the bans by all 4^(n+1) paired-bit histories costs 2^(-b). -/
def exponent (b n : ℕ) := b + 3*(n+1)

def sampleTape (p : ℕ → ℕ) : Tape := fun i => (p (2*i)).testBit 0
def listTape (p : ℕ → ℕ) : Tape := fun i => (p (2*i)).testBit 1

theorem paired_code {p : α → Moves Z} (hp : V T (fun t => (Games Z).c (p t))) (j : ℕ) :
    V T (fun t => IU1082.real (fun i => (p t (2*i)).testBit j)) := by
  apply V.real
  have idx := (Num.const 2).mul (Num.last T)
  have num := codeMove (p:=fun a : α × ℕ => p a.1) (hp.up (N Z)) idx
  exact testCode num (Num.const j)

def paired (p : Moves Z) (j : ℕ) : R M :=
  ⟨fun i => (p (2*i)).testBit j,(paired_code (p:=id) (V.self (Games Z).toBox) j).memM p⟩

def clean (b : ℕ) (p : ℕ → ℕ) :=
  ∀ n, ¬banned (exponent b n) (p (2*n+1)) (sampleTape p)

theorem clean_code (Z : TransitiveZF M) (b : ℕ) :
    D (Games Z).toBox (fun p => clean b p.fn) := by
  let G := (Games Z).toBox
  have n := Num.last G
  have idx := ((Num.const 2).mul n).succ
  have ban := codeMove (p:=Prod.fst) (V.fst G (N Z)) idx
  have cost := (Num.const b).add ((Num.const 3).mul n.succ)
  have raw := (paired_code (p:=id) (V.self G) 0).up (N Z)
  exact D.each (N Z) (codeBan (T:=G.prod (N Z)) (z:=fun t => paired t.1 0) cost ban raw).not

def rowsOf (e : Numbering A) (x : R M) (i : I) (j : ℕ) :=
  x.val (Nat.pair (e.num i) j)

theorem splitCode (e : Numbering A) :
    ∃ r : R M → Samples A, V (Box.real Z) (fun t => (maps A (reals Z)).c (r t)) ∧
      ∀ t, arr (r t) = rowsOf e t := by
  let B := Box.real Z
  apply makeSamples (T:=B)
  have i := (e.code.comp (f:=Prod.snd) (V.snd B A.toBox)).up (N Z)
  have j := Num.last (B.prod A.toBox)
  have r := (V.fst B A.toBox).up (N Z)
  exact ((i.pair j).v.mem r).congr fun _ => IU1082.mem_real _ _

def splitReal (e : Numbering A) := (splitCode e).choose

theorem split_spec (e : Numbering A) (x : R M) :
    arr (splitReal e x) = rowsOf e x := (splitCode e).choose_spec.2 x

def numIndex (Z : TransitiveZF M) : Numbering (naturals Z) :=
  ⟨id,injective_id,V.self (N Z)⟩

variable {S : Setoid (R M)} {hS : Internal Z S}

def fairWin (e : Numbering A) (a : Samples A) (f : Output A hS) (B : U) (b : ℕ)
    (p : Moves Z) :=
  IU1082.real (sampleTape p.fn) ∈ B ∧ clean b p.fn ∧
    listsFor a f (splitReal e (paired p 0)) (splitReal (numIndex Z) (paired p 1))

theorem codedWin (e : Numbering A) (a : Samples A) (f : Output A hS)
    {B : U} (hB : B ∈ M) (b : ℕ) :
    D (Games Z).toBox (fairWin e a f B b) := by
  let G := (Games Z).toBox
  have x := paired_code (p:=id) (V.self G) 0
  have y := paired_code (p:=id) (V.self G) 1
  have r := (splitCode e).choose_spec.1.comp (r:=fun p => paired p 0) x
  have u := (splitCode (numIndex Z)).choose_spec.1.comp (r:=fun p => paired p 1) y
  have rel := (listRelation a f).comp
    (r:=fun p => (splitReal e (paired p 0),splitReal (numIndex Z) (paired p 1))) (r.pairing u)
  exact (x.mem (V.const hB)).and ((clean_code Z b).and rel)

/-- Every budget and internal domain gives a determined game on the
actual paired-bit and clopen-ban alphabet, coded by natural moves. -/
theorem fairGame (ad : AD M) (e : Numbering A) (a : Samples A) (f : Output A hS)
    {B : U} (hB : B ∈ M) (b : ℕ) :
    ∃ W ∈ M, (∀ z, z ∈ W ↔ ∃ p : Moves Z, fairWin e a f B b p ∧ seqCode p.fn = z) ∧
      (Wins M W 0 ∨ Wins M W 1) := by
  obtain ⟨W,hW,hw⟩ := (codedWin e a f hB b).set
  refine ⟨W,hW,hw,ad W hW ?_⟩
  intro z hz
  obtain ⟨p,_,rfl⟩ := (hw z).mp hz
  exact ⟨p.fn,rfl⟩

end InternalRHead
