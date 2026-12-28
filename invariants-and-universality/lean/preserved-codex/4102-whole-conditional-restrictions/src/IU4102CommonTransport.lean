import IU4102SlidingWindows
import IU4102JointMoves
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k U₀ U₁ D₀ D₁ Y₀ Y₁ A₀ A₁ : V}

/-- Transport through the first action on passing streams. Applying the
second action to the same source retains the entire common prefix. -/
theorem commonTransport (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w) (ka : k ∈ a)
    (fl : DiagramMove w a L W U₀ D₀ Y₀) (fm : DiagramMove w a L W U₁ D₁ Y₁)
    (below : BankBelow U₀ U₁ k) (ta : RealTests w A₀) (tb : RealTests w A₁) :
    ∃ x y Z T, Passes w A₀ x ∧ Passes w A₁ y ∧ val p x Z ∧ val p y T ∧
      DiagramMove w a L W U₀ Z T ∧ ∃ T', DiagramMove w a L W U₁ Z T' ∧ RawBelow T T' k := by
  obtain ⟨g,lift'⟩ := liftGraph H num bank fl.per trees
  obtain ⟨x,y,xy,px,py⟩ :=
    openTransport H trees.nats ad (lift'.isOpen H num bank fl.per trees) ta tb
  obtain ⟨gx,gy⟩ := typed lift'.fn xy
  obtain ⟨Z,xz⟩ := total chart.fn gx
  obtain ⟨T,yt⟩ := total chart.fn gy
  have first := ((lift'.read x y).mp xy).2.diagram H num bank trees fl.per chart xz yt
  obtain ⟨T',rt,read⟩ := fm.per.diagram H trees first.source
  have second : DiagramMove w a L W U₁ Z T' := ⟨fm.per,first.source,rt,(read T').mpr rfl⟩
  exact ⟨x,y,Z,T,px,py,xz,yt,first,T',second,
    first.below H trees second ka below (fun _ _ _ => Iff.rfl)⟩

#print axioms commonTransport

end IU4102.Native
