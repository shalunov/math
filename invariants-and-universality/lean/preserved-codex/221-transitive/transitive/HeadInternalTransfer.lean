import HeadPositiveFibres
import HeadCategoryCapture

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

def offsetM (Z : TransitiveZF M) (p : ℕ) (x y : R M) : R M :=
  ⟨offset p x.val y.val,(codeOffset p (T:=N Z)
    (V.const x.property) (V.const y.property)).memM 0⟩

/-- The offset on the shared rows is an actual finite modification
of the random tape. The base remains a throughout. -/
theorem offset_draw (e : Numbering A) (a : Samples A) (p : ℕ) (x y : R M) :
    draw a (splitReal e (offsetM Z p x y)) =
      draw a (splice (rows e p.unpair.1) (splitReal e x) (splitReal e y)) := by
  apply finite_changes
  intro i
  obtain ⟨k,hk⟩ := flips_finite p
  refine (finite_Iio k).subset ?_
  intro j diff
  change j < k
  by_contra! ge
  apply diff
  rw [split_spec]
  change offset p x.val y.val (Nat.pair (e.num i) j) =
    ((if i ∈ rows e p.unpair.1 then splitReal e x i else splitReal e y i) : R M).val j
  have ex := congrFun (congrFun (split_spec e x) i) j
  have ey := congrFun (congrFun (split_spec e y) i) j
  by_cases lt : e.num i < p.unpair.1
  · rw [ite_eq_left ((mem_rows _ _ _).mpr lt)]
    refine Eq.trans ?_ ex.symm
    simp [offset,blend,maskRows,lt,rawXor,rowsOf,hk _ (ge.trans (Nat.right_le_pair (e.num i) j))]
  · rw [ite_eq_right (mt (mem_rows _ _ _).mp lt)]
    refine Eq.trans ?_ ey.symm
    simp [offset,blend,maskRows,lt,rowsOf]

theorem positive_links (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ F : Finset I, PositiveOn Z fun x => PositiveOn Z (Linked e a f F x) := by
  obtain ⟨W,hw⟩ := positive_window ad e a cnt f
  obtain ⟨n,p,_,pos,lower⟩ := uniform_lower hw
  have big := W.positive_bond (n:=n) (p:=p) (pos.trans_le (W.average lower)).ne'
  refine ⟨rows e p.unpair.1,positive_mono big (fun x hx => positive_mono hx (fun y h => ?_))⟩
  obtain ⟨left,right⟩ := W.bond_inside h
  have eq := (bonded hw x (offsetM Z p x y) left right).mp ⟨n,h⟩
  rw [offset_draw] at eq
  exact eq

theorem fair_capture [Infinite I] (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) : Capture e a f .fair := by
  obtain ⟨F,hF⟩ := positive_links ad (compressed e) a cnt f
  exact positive_capture e a f F hF

/-- No capture, selection, or section hypotheses remain. -/
theorem infinite_capture (Z : TransitiveZF M) (ad : AD M) : InfiniteCapture Z := by
  intro I _ A e a S hS cnt f m
  cases m
  · exact fair_capture ad e a cnt f
  · exact category_capture ad e a cnt f

/-- Least-Supports, corollary rhead, at the supplied transitive
membership model. Each arm chooses its own fixed head and its own
total internal function on the retained degree tuples. -/
theorem ls_cor_rhead (Z : TransitiveZF M) (ad : AD M)
    {J : Type} {B : SortM Z J} (e : Numbering B) (a : Samples B)
    {R₀ : Setoid (R M)} (internal : Internal Z R₀) (cnt : CountableClasses Z R₀)
    (f : Output B internal) :
    Head e a f .fair ∧ Head e a f .category :=
  transfer (infinite_capture Z ad) e a cnt f

end InternalRHead
