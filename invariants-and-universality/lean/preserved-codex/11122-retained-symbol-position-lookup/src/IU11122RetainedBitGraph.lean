import IU11122GroundIndexRoster

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {k j x b μ S β γ z C I C₀ f h bits T t m r i : V.obj}

/-- The bit predicate is a first-order condition on two actual graphs.
The last argument is an index in a word, with the omega guard added
by RetainedWord. -/
def RetainedBit (V : ZFCModel.{0}) (C₀ h bits one t m : V.obj) :=
  V.mem t C₀ ∧ ∃ i p, V.atPair h t i ∧ p = V.ordered i m ∧ V.atPair bits p one

def RetainedWord (V : ZFCModel.{0}) (C₀ h bits one ω t r : V.obj) :=
  ∀ m, V.mem m r ↔ V.mem m ω ∧ RetainedBit V C₀ h bits one t m

theorem retained_word_unique {s : V.obj}
    (a : RetainedWord V C₀ h bits V.one V.omega t r)
    (b : RetainedWord V C₀ h bits V.one V.omega t s) : r = s :=
  V.laws.ext _ _ (fun m => (a m).trans (b m).symm)

/-- Separate the word in omega even for an input outside C₀. -/
theorem retained_word (V : ZFCModel.{0}) (C₀ h bits t : V.obj) :
    ∃ r, V.mem r (V.power V.omega) ∧ RetainedWord V C₀ h bits V.one V.omega t r := by
  obtain ⟨r,eq⟩ := V.cut V.omega (push C₀ (push h (push bits (push V.one (V.env t)))))
    (fun s => RetainedBit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold RetainedBit; int16410)
  exact ⟨r,(V.laws.power_spec _ _).mpr (fun m mm => ((eq m).mp mm).1),eq⟩

/-- Bounded collection selects the unique separated subset, without
asking for an enumeration of C₀ or a point of the index set. -/
theorem retained_word_graph (V : ZFCModel.{0}) (S C₀ h bits : V.obj) :
    ∃ T, V.Map T S (V.power V.omega) ∧
      ∀ t, V.mem t S → RetainedWord V C₀ h bits V.one V.omega t (V.app T t) := by
  obtain ⟨u,rel⟩ := V.relate S (V.power V.omega)
    (push C₀ (push h (push bits (push V.one (V.env V.omega)))))
    (fun s => RetainedWord V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold RetainedWord RetainedBit; int16410)
  change V.Rel S (V.power V.omega) u (RetainedWord V C₀ h bits V.one V.omega) at rel
  exact select rel (fun t _ => retained_word V C₀ h bits t)

/-- Check the address and both graph domains before interpreting a bit. -/
theorem retained_address (prod : ProdSet V.toSets k V.omega j)
    (incl : V.sub I k) (inv : V.Map h C₀ I) (arr : V.Map bits j V.two)
    (mt : V.mem t C₀) (mm : V.mem m V.omega) :
    V.mem (V.app h t) I ∧ V.mem (V.ordered (V.app h t) m) j ∧
    V.mem (V.app bits (V.ordered (V.app h t) m)) V.two := by
  have mi := (inv.2 _ mt).1
  have mp := (prod _).mpr ⟨_,_,incl _ mi,mm,rfl⟩
  exact ⟨mi,mp,(arr.2 _ mp).1⟩

theorem retained_bit_iff (prod : ProdSet V.toSets k V.omega j)
    (incl : V.sub I k) (inv : V.Map h C₀ I) (arr : V.Map bits j V.two)
    (mm : V.mem m V.omega) :
    RetainedBit V C₀ h bits V.one t m ↔
      V.mem t C₀ ∧ V.app bits (V.ordered (V.app h t) m) = V.one := by
  constructor
  · rintro ⟨mt,i,_,hi,rfl,hb⟩
    rw [map_at inv hi]
    exact ⟨mt,map_at arr hb⟩
  rintro ⟨mt,hit⟩
  have mp := (retained_address prod incl inv arr mt mm).2.1
  exact ⟨mt,_,_,(inv.2 _ mt).2,rfl,hit ▸ (arr.2 _ mp).2⟩

end
end IU11122
