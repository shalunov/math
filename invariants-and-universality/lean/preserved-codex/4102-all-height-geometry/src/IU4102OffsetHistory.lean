import IU4102FiniteGeometry
import IU4102CodedObservers
import IU4102CanonicalLadderPlan
import IU4102CrossLimitKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem sameGraph (H : ZF V) {A B C : V → Prop} {m n : V}
    (gm : graph m A B) (gn : graph n A C)
    (agree : ∀ i x y, val m i x → val n i y → x = y) : m = n := by
  apply graphValUnique H gm gn
  intro i x
  constructor
  · intro ix
    obtain ⟨y,iy⟩ := total gn (typed gm ix).1
    exact (agree i x y ix iy).symm ▸ iy
  · intro ix
    obtain ⟨y,iy⟩ := total gm (typed gn ix).1
    exact (agree i y x iy ix) ▸ iy

theorem sameSlots (H : ZF V) {w Z C b m n : V}
    (gm : SlotMap w Z C b m) (gn : SlotMap w Z C b n)
    (agree : ∀ D f g k x y, val m D f → val n D g → val f k x → val g k y → x = y) :
    m = n :=
  sameGraph H gm gn fun D f g df dg =>
    sameGraph H (typed gm df).2 (typed gn dg).2 fun k x y => agree D f g k x y df dg

def OffsetHistory (w Z C B E u i H' : V) : Prop :=
  fam H' (el i) ∧ ∀ r m, val H' r m →
    ∃ b, tail u r b ∧ SlotMap w Z C b m ∧ Aligned B E r b m

theorem OffsetHistory.read (H : ZF V) {w Z C B E u i T r m b : V}
    (hist : OffsetHistory w Z C B E u i T) (rm : val T r m) (tb : tail u r b) :
    SlotMap w Z C b m ∧ Aligned B E r b m := by
  obtain ⟨_,tc,g⟩ := hist.2 r m rm
  exact (tailUnique H tc tb) ▸ g

theorem offsetBelow (H : ZF V) {u i d r b : V}
    (ou : ord u) (oi : ord i) (ui : u ∈ i) (td : tail u i d)
    (ri : r ∈ i) (tb : tail u r b) : b ∈ d := by
  by_cases ru : r ∈ u
  · exact emptyBelow H (reverseTail (ou.1 r ru) tb) td.1 (strictTailPositive H ui td)
  obtain ⟨od,f,gf,onto,mon⟩ := td
  obtain ⟨t,tr⟩ := onto r ri ru
  exact (tailUnique H (restrictTail H oi od gf onto mon tr) tb) ▸ (typed gf tr).1

theorem offsetLimit (H : ZF V) {u i d : V}
    (oi : ord i) (ui : u ∈ i) (td : tail u i d) (ld : lim d) : lim i := by
  refine ⟨fun z => z u ui,?_⟩
  rintro ⟨j,sj⟩
  have uj := (sj u).mp ui
  have nju : j ∉ u := fun ju => noSelfMem H j (uj.elim
    (fun e => (ordMember oi (succMem sj)).1 u e j ju) (fun e => e ▸ ju))
  obtain ⟨od,f,gf,onto,mon⟩ := td
  obtain ⟨b,bj⟩ := onto j (succMem sj) nju
  apply ld.2
  refine ⟨b,fun t => ⟨?_,fun p => p.elim (od.1 b (typed gf bj).1 t)
    (fun e => e.symm ▸ (typed gf bj).1)⟩⟩
  intro tD
  obtain ⟨x,tx⟩ := total gf tD
  rcases (sj x).mp (typed gf tx).2.1 with xj|rfl
  · exact .inl ((mon t b x j tx bj).mpr xj)
  · exact .inr (tailUnique H (restrictTail H oi od gf onto mon tx)
      (restrictTail H oi od gf onto mon bj))

end IU4102.Native
