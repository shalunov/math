import PinsBound351

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X]

/-- A presentation on an arbitrary nonempty forcing in universe u. -/
structure Virtual (F : Setoid X) where
  P : Type u
  [ord : Preorder P]
  [ne : Nonempty P]
  t : Path P → X
  name : Name t
  stable : Eqv F t t

attribute [instance] Virtual.ord Virtual.ne

/-- The ground virtual label b occurs in the enumeration a, tested on
the independent product of their own forcings. -/
def HasLabel {F : Setoid X} (a : Virtual.{u,x} (jump F)) (b : Virtual.{u,x} F) :=
  ∀ᶠ z in gen (a.P × b.P), ∃ j, F.r (b.t z.snd) (a.t z.fst j)

theorem virtual_trans {F : Setoid X}
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {a b c : Virtual.{u,x} F} (ab : Eqv F a.t b.t) (bc : Eqv F b.t c.t) :
    Eqv F a.t c.t := by
  refine Nice.force ((a.name.prod c.name) _ mF) ?_
  rintro ⟨p,r⟩ g hg
  obtain ⟨q⟩ := b.ne
  obtain ⟨z,hz,hg',h1,h2⟩ := gen_exists ((p,r),q)
    ((gen_fst.eventually hg).and ((gen_13.eventually ab).and (gen_23.eventually bc.flip)))
  exact ⟨z.fst,hz.left,hg',F.trans h1 (F.symm h2)⟩
end Pins
#print axioms Pins.virtual_trans
