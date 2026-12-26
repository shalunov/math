import HeadPositive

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
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

def negateM (Z : TransitiveZF M) (r : R M) : R M :=
  ⟨fun i => !r.val i,by
    have v : V (N Z) (fun _ => IU1082.real (fun i => !r.val i)) := by
      apply V.real
      have i := Num.last (N Z)
      apply (i.v.mem (V.const r.property)).not.congr
      intro p
      rw [IU1082.mem_real]
      simp
    exact v.memM 0⟩

def signs (Z : TransitiveZF M) (r : R M) := joined Z r (negateM Z r)

theorem codeSigns (Z : TransitiveZF M) :
    V (Box.real Z) (fun r => IU1082.real (signs Z r).val) := by
  have v : V (Box.real Z) (fun r => IU1082.real (negateM Z r).val) := by
    apply V.real
    have i := Num.last (Box.real Z)
    apply (i.v.mem (V.fst (Box.real Z) (N Z))).not.congr
    intro p
    change (¬nat p.2 ∈ IU1082.real p.1.val) ↔ (!p.1.val p.2) = true
    rw [IU1082.mem_real]
    simp
  exact codedJoin (x:=fun r : R M => r.val) (y:=fun r => (negateM Z r).val)
    (V.self (Box.real Z)) v

theorem signs_yes (Z : TransitiveZF M) (r : R M) (i : ℕ) :
    (signs Z r).val (2*i) = r.val i := by
  change MissingMass.join (r.val,(negateM Z r).val) (2*i) = _
  simp [MissingMass.join]

theorem signs_no (Z : TransitiveZF M) (r : R M) (i : ℕ) :
    (signs Z r).val (2*i+1) = !r.val i := by
  change MissingMass.join (r.val,(negateM Z r).val) (2*i+1) = _
  simp [MissingMass.join,negateM,show (2*i+1)/2 = i by omega]

/-- Both signs of every output bit are witnessed by open tests on
the same positive closed domain. -/
structure Window (_Z : TransitiveZF M) where
  out : Basis
  values : ℕ → Basis
  internalOut : opensCode (fun _ => out) ∈ M
  internalBits : opensCode values ∈ M
  positive : fairHaar (basicOpen out)ᶜ ≠ 0

def ExactWindow (e : Numbering A) (a : Samples A) (f : Output A hS) (W : Window Z) :=
  ∀ x : R M, x.val ∉ basicOpen W.out → ∃ u : Listing Z, listsFor a f (splitReal e x) u ∧
    ∀ i j, (arr u i j = true ↔ x.val ∈ basicOpen (W.values (2*Nat.pair i j))) ∧
      (arr u i j = false ↔ x.val ∈ basicOpen (W.values (2*Nat.pair i j+1)))

theorem window_piece (Z : TransitiveZF M) (ad : AD M) {W : U} (hw : W ∈ M)
    (ht : IU821Internal.Total M W) :
    ∃ c : Piece M, Works W c ∧ fairHaar (onSet c) ≠ 0 := by
  let empty : Basis := fun _ => False
  have m : IPred (asZF Z) empty := IPred.fin _ (by simp [empty])
  have h : basicOpen empty = ∅ := by ext; simp [basicOpen,empty]
  obtain ⟨c,v,t,_⟩ := IU821Internal.positive_piece (asZF Z) (asAD Z ad) hw ht m.mem
    (by rw [h]; simp)
  exact ⟨c,v,t⟩

theorem double_relation (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ W ∈ M, IU821Internal.Total M W ∧ ∀ x y : R M, IU821Internal.holds W x.val y.val →
      ∃ r : R M, CompleteRows e a f x r ∧ signs Z r = y := by
  let B := Box.real Z
  let P := B.prod B
  have p := complete_code e a f
  let H := Box.make Z (fun u : {t : R M × R M // CompleteRows e a f t.1 t.2} => P.c u.val)
    p.restrict
  have g := ((V.fst B B).pairing ((codeSigns Z).comp (r:=Prod.snd) (V.snd B B))).comp
    (r:=fun u : {t : R M × R M // CompleteRows e a f t.1 t.2} => u.val) (V.self H)
  refine ⟨_,g.image,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := responseList e a f cnt ⟨x,hx⟩
    exact ⟨_,(signs Z y).property,ZFSet.mem_range.mpr ⟨⟨(⟨x,hx⟩,y),hy⟩,rfl⟩⟩
  · intro x y h
    obtain ⟨⟨⟨u,v⟩,hv⟩,t⟩ := ZFSet.mem_range.mp h
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective t
    have e₁ : u = x := (reals Z).inj h₁
    exact ⟨v,e₁ ▸ hv,(reals Z).inj h₂⟩

theorem positive_window (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ W : Window Z, ExactWindow e a f W := by
  obtain ⟨w,hw,ht,eq⟩ := double_relation e a cnt f
  obtain ⟨c,hc,hp⟩ := window_piece Z ad hw ht
  have v := IFun.const (asZF Z) ℕ c
  have co : opensCode (fun _ => c.1.val) ∈ M := by
    exact ((v.app1.up Word).mark (IFun.snd (asZF Z) ℕ Word)).mem
  have bits : opensCode (fun i v => c.2.val (i,v)) ∈ M := by
    have p := (v.app2.up Word).mark (IFun.id (asZF Z) (ℕ × Word))
    exact p.mem
  refine ⟨⟨_,_,co,bits,hp⟩,fun x hx => ?_⟩
  obtain ⟨y,hy,by'⟩ := hc x hx
  obtain ⟨r,hr,er⟩ := eq x y hy
  refine ⟨splitReal (numIndex Z) r,hr,fun i j => ?_⟩
  rw [split_spec]
  change (r.val (Nat.pair i j) = true ↔ x.val ∈ yesSet c _) ∧
    (r.val (Nat.pair i j) = false ↔ x.val ∈ yesSet c _)
  rw [← by',← by',← er,signs_yes,signs_no]
  simp

end InternalRHead
