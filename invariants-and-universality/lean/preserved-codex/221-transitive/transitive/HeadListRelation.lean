import HeadModelBridge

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

def CompleteRows (e : Numbering A) (a : Samples A) (f : Output A hS) (x y : R M) :=
  listsFor a f (splitReal e x) (splitReal (numIndex Z) y)

theorem complete_code (e : Numbering A) (a : Samples A) (f : Output A hS) :
    D ((Box.real Z).prod (Box.real Z)) (fun p => CompleteRows e a f p.1 p.2) := by
  let B := Box.real Z
  have x := (splitCode e).choose_spec.1.up B
  have y := (splitCode (numIndex Z)).choose_spec.1.comp (r:=Prod.snd) (V.snd B B)
  exact (listRelation a f).comp (r:=fun t : R M × R M =>
    (splitReal e t.1,splitReal (numIndex Z) t.2)) (x.pairing y)

theorem complete_relation (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ W ∈ M, IU821Internal.Typed M W ∧ IU821Internal.Total M W ∧
      ∀ x y : R M, IU821Internal.holds W x.val y.val ↔ CompleteRows e a f x y := by
  obtain ⟨W,hW,h⟩ := (complete_code e a f).set
  have rel (x y : R M) : IU821Internal.holds W x.val y.val ↔ CompleteRows e a f x y := by
    rw [IU821Internal.holds,h]
    constructor
    · rintro ⟨⟨u,v⟩,hu,eq⟩
      obtain ⟨a₁,a₂⟩ := ZFSet.pair_injective eq
      obtain rfl := (reals Z).inj (show (reals Z).c u = (reals Z).c x from a₁)
      obtain rfl := (reals Z).inj (show (reals Z).c v = (reals Z).c y from a₂)
      exact hu
    · exact fun he => ⟨(x,y),he,rfl⟩
  refine ⟨W,hW,?_,?_,rel⟩
  · intro p hp
    obtain ⟨⟨x,y⟩,_,rfl⟩ := (h p).mp hp
    exact ⟨x.val,y.val,x.property,y.property,rfl⟩
  · intro x hx
    obtain ⟨y,hy⟩ := responseList e a f cnt ⟨x,hx⟩
    exact ⟨y.val,y.property,(rel ⟨x,hx⟩ y).mpr hy⟩

theorem complete_iff (e : Numbering A) (a : Samples A) (f : Output A hS) (x y : R M) :
    CompleteRows e a f x y ↔ ∀ z : R M, (∃ n, ∀ j, y.val (Nat.pair n j) = z.val j) ↔
      Quotient.mk S z = f (draw a (splitReal e x)) := by
  let u := splitReal (numIndex Z) y
  have h (n : ℕ) : (u n).val = fun j => y.val (Nat.pair n j) :=
    congrFun (split_spec (numIndex Z) y) n
  unfold CompleteRows listsFor Lists
  apply forall_congr'
  intro z
  apply iff_congr _ (cell_iff z)
  apply exists_congr
  intro n
  exact ⟨fun t j => congrFun ((h n).symm.trans (congrArg Subtype.val t)) j,
    fun t => Subtype.ext ((h n).trans (funext t))⟩

end InternalRHead
