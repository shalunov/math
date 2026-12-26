import HeadFunctions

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

def reals (Z : TransitiveZF M) : SortM Z (R M) :=
  ⟨Box.real Z,fun _ _ h => Subtype.ext (IU1082.real_injective h)⟩

def Internal (Z : TransitiveZF M) (S : Setoid (R M)) : Prop :=
  D ((Box.real Z).prod (Box.real Z)) (fun p => S p.1 p.2)

def cell (S : Setoid (R M)) (q : Quotient S) :=
  ZFSet.range fun x : {r : R M // Quotient.mk S r = q} => IU1082.real x.val.val

theorem cell_iff {S : Setoid (R M)} {q : Quotient S} (r : R M) :
    IU1082.real r.val ∈ cell S q ↔ Quotient.mk S r = q := by
  rw [cell,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x,h⟩,e⟩
    obtain rfl : x = r := Subtype.ext (IU1082.real_injective e)
    exact h
  · exact fun h => ⟨⟨r,h⟩,rfl⟩

theorem cell_inj (S : Setoid (R M)) : Injective (cell S) := by
  intro p q e
  obtain ⟨r,rfl⟩ := Quotient.mk_surjective p
  exact (cell_iff r).mp (e ▸ (cell_iff r).mpr rfl)

theorem codedCell {S : Setoid (R M)} (h : Internal Z S) :
    V (Box.real Z) (fun x : R M => cell S (Quotient.mk S x)) := by
  apply V.subset (Box.real Z)
  · intro x u hu
    obtain ⟨r,rfl⟩ := ZFSet.mem_range.mp hu
    exact ((Box.real Z).spec _).mpr ⟨r.val,rfl⟩
  exact D.congr h fun p => (show S p.1 p.2 ↔ Quotient.mk S p.2 = Quotient.mk S p.1 from
    ⟨fun e => Quotient.sound (S.symm e),fun e => S.symm (Quotient.exact e)⟩).trans
      (cell_iff p.2).symm

def classes {S : Setoid (R M)} (h : Internal Z S) : SortM Z (Quotient S) where
  c := cell S
  set := ZFSet.range fun r => cell S (Quotient.mk S r)
  ok := (codedCell h).image
  spec u := by
    rw [ZFSet.mem_range]
    constructor
    · exact fun ⟨r,hr⟩ => ⟨Quotient.mk S r,hr⟩
    · rintro ⟨q,hq⟩
      obtain ⟨r,rfl⟩ := Quotient.mk_surjective q
      exact ⟨r,hq⟩
  inj := cell_inj S

def turing (M : U) : Setoid (R M) := Setoid.ker (fun r => actualDegree r.val)

theorem sameDegree (r s : R M) : deg M r.val = deg M s.val ↔
    actualDegree r.val = actualDegree s.val := by
  constructor
  · intro e
    exact (mem_deg r.property).mp (e ▸ (mem_deg r.property (r:=r.val)).mpr rfl)
  · intro e
    apply ZFSet.ext
    intro u
    constructor
    · intro hu
      obtain ⟨⟨x,hx,h⟩,rfl⟩ := ZFSet.mem_range.mp hu
      exact (mem_deg hx).mpr (h.trans e)
    · intro hu
      obtain ⟨⟨x,hx,h⟩,rfl⟩ := ZFSet.mem_range.mp hu
      exact (mem_deg hx).mpr (h.trans e.symm)

theorem internalTuring (Z : TransitiveZF M) : Internal Z (turing M) := by
  have v := V.degree (x:=fun x : R M => x) (Z:=Z) (V.self (Box.real Z))
  exact ((v.up (Box.real Z)).eq (v.comp (r:=Prod.snd)
    (V.snd (Box.real Z) (Box.real Z)))).congr fun p => sameDegree p.1 p.2

abbrev degrees (Z : TransitiveZF M) := classes (internalTuring Z)

def original : Quotient (turing M) → ActualDegrees :=
  Quotient.lift (fun r : R M => actualDegree r.val) (fun _ _ e => e)

theorem original_inj : Injective (original (M:=M)) := by
  intro p q
  obtain ⟨r,rfl⟩ := Quotient.mk_surjective p
  obtain ⟨s,rfl⟩ := Quotient.mk_surjective q
  exact fun e => Quotient.sound e

theorem degree_code (Z : TransitiveZF M) (r : R M) :
    (degrees Z).c (Quotient.mk (turing M) r) = deg M r.val := by
  apply ZFSet.ext
  intro t
  change t ∈ cell (turing M) _ ↔ _
  constructor
  · intro ht
    obtain ⟨⟨s,hs⟩,rfl⟩ := ZFSet.mem_range.mp ht
    exact (mem_deg s.property).mpr (Quotient.exact hs)
  · intro ht
    obtain ⟨⟨s,hs,e⟩,rfl⟩ := ZFSet.mem_range.mp ht
    exact (cell_iff (S:=turing M) ⟨s,hs⟩).mpr (Quotient.sound e)

theorem codedJoin {T : Box Z α} {x y : α → Tape}
    (u : V T (fun t => IU1082.real (x t))) (v : V T (fun t => IU1082.real (y t))) :
    V T (fun t => IU1082.real (MissingMass.join (x t,y t))) := by
  apply V.real
  let N := Box.nat Z
  have k := Num.last (T.prod N)
  have i := (Num.last T).up N
  have ev := (Num.const 2).mul k
  have l := (i.eq ev).and (k.v.mem ((u.up N).up N))
  have r := (i.eq ev.succ).and (k.v.mem ((v.up N).up N))
  apply (D.some N (l.or r)).congr
  rintro ⟨t,n⟩
  change (∃ j, n = 2*j ∧ nat j ∈ IU1082.real (x t) ∨
    n = 2*j+1 ∧ nat j ∈ IU1082.real (y t)) ↔ MissingMass.join (x t,y t) n = true
  simp only [IU1082.mem_real,MissingMass.join]
  constructor
  · rintro ⟨j,⟨e,h⟩|⟨e,h⟩⟩
    · rw [ite_eq_left (by omega),show n / 2 = j by omega,h]
    · rw [ite_eq_right (by omega),show n / 2 = j by omega,h]
  · intro h
    refine ⟨n/2,?_⟩
    split at h
    · exact .inl ⟨by omega,h⟩
    · exact .inr ⟨by omega,h⟩

def joined (Z : TransitiveZF M) (x y : R M) : R M :=
  ⟨MissingMass.join (x.val,y.val),
    (codedJoin (T:=N Z) (x:=fun _ => x.val) (y:=fun _ => y.val)
      (V.const x.property) (V.const y.property)).memM 0⟩

variable {I : Type} {A : SortM Z I}
abbrev Samples (A : SortM Z I) := MapM A (reals Z)
abbrev Inputs (A : SortM Z I) := MapM A (degrees Z)

def draw (a r : Samples A) : Inputs A where
  fn i := Quotient.mk (turing M) (joined Z (a i) (r i))
  coded := (codedCell (internalTuring Z)).comp (r:=fun i => joined Z (a i) (r i))
    (codedJoin (x:=fun i => (a i).val) (y:=fun i => (r i).val) a.coded r.coded)

theorem draw_original (a r : Samples A) (i : I) :
    original (draw a r i) = actualDegree (MissingMass.join ((a i).val,(r i).val)) := rfl

theorem codedDraw (a : Samples A) :
    V (maps A (reals Z)).toBox (fun r => (maps A (degrees Z)).c (draw a r)) := by
  let T := (maps A (reals Z)).toBox
  apply curryM (f:=fun r => draw a r)
  apply (codedCell (internalTuring Z)).comp
    (r:=fun p : Samples A × I => joined Z (a p.2) (p.1 p.2))
  exact codedJoin (T:=T.prod A.toBox) (x:=fun p => (a p.2).val) (y:=fun p => (p.1 p.2).val)
    (a.coded.comp (r:=Prod.snd) (V.snd T A.toBox))
    (evalM (A:=A) (B:=reals Z) (T:=T.prod A.toBox) (f:=Prod.fst) (x:=Prod.snd) (V.fst T A.toBox) (V.snd T A.toBox))

end InternalRHead
