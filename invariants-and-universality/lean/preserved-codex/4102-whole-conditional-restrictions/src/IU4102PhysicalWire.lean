import IU4102JointWiredRows
import IU4102JointTrace
import IU4102SplitReplace
import IU4102JointRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p k i j h x y r D Y S P Q R t : V}

/-- Wiring installs the specified labels at the split and leaves every other row intact. -/
theorem PhysicalChart.physicalWire (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (off : OffRank w I z o N k S) (ka : k ∈ a) (gh : maps h w w) (gx : maps x w w)
    (yd : val p y D) (ry : val p r Y)
    (wire : FixedHead w y S r r ∧ AlignedDigits w I z o N k h r x) :
    OffSplit k D Y ∧ LabelRead w I z o k h Y x := by
  have yx := (typed chart.fn ry).2
  refine ⟨?_,wire.2.onEndpoint H hw num bank chart gh ka gx yx ry (fun _ => Iff.rfl)⟩
  intro l ne
  by_cases la : l ∈ a
  · exact chart.offRank H hw num bank off yd ry wire.1 la ne
  have rd := (chart.space D).mp (typed chart.fn yd).2
  have raw := (chart.space Y).mp yx
  exact fun _ => iff_of_false (fun v => la (typed rd.family v).1)
    (fun v => la (typed raw.family v).1)

theorem WiredRead.physical (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (off : OffRank w I z o N k S) (ka : k ∈ a) (gh : maps h w w) (gx : maps x w w)
    (wire : WiredRead w I z o N k h S P Q R)
    (ty : val P t y) (tx : val Q t x) (tr : val R t r) (yd : val p y D) (ry : val p r Y) :
    OffSplit k D Y ∧ LabelRead w I z o k h Y x := by
  obtain ⟨join,align,_⟩ := wire _ _ _ _ ty tx tr
  exact chart.physicalWire H hw num bank off ka gh gx yd ry ⟨join,align⟩

theorem LabelRead.after (H : ZF V) (ka : k ∈ a) (read : LabelRead w I z o k h D x)
    (post : RawAfter a D Y k) : LabelRead w I z o k h Y x :=
  read.transfer (post k ka (noSelfMem H k))

theorem LabelRead.through (read : LabelRead w I z o k h D x)
    (same : ThroughRows k i j D Y) : LabelRead w I z o k h Y x :=
  read.transfer (same k (.inl rfl))

#print axioms PhysicalChart.physicalWire
#print axioms WiredRead.physical
#print axioms LabelRead.after
#print axioms LabelRead.through

end IU4102.Native
