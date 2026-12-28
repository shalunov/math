import IU4102JointCompatibleWords
import IU4102MatchCell
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p k D T : V}

/-- Agreement of the entire split row persists under simultaneous
approximation by physical cylinders of arbitrarily large finite length. -/
theorem PhysicalChart.equalAtLimit (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (dx : D ∈ X) (tx : T ∈ X)
    (lim : ∀ d, d ∈ w → ∃ Y Z, Y ∈ X ∧ Z ∈ X ∧
      Near w I z o N d Y D ∧ Near w I z o N d Z T ∧ SameSplit k Y Z) :
    SameSplit k D T := by
  have rd := (chart.space D).mp dx
  have rt := (chart.space T).mp tx
  apply rawByCells H rd rt ka
  rintro m r mw ⟨f,df,fr⟩
  obtain ⟨s,g,tg,gs⟩ := rt.cellAt ka mw
  have eq : r = s := by
    apply cellDetermined H (typed (rd.roster df) fr).2 (typed (rt.roster tg) gs).2
    intro n nw
    obtain ⟨j,pos⟩ := bank.position H hw num ka mw nw
    obtain ⟨d,dw,jd⟩ := hw.1.2 j (pos.extent bank).1
    obtain ⟨Y,Z,yx,_,left,right,same⟩ := lim d dw
    obtain ⟨u,h,yh,hu⟩ := ((chart.space Y).mp yx).cellAt ka mw
    have l := left j k m n u r (succMem jd) pos ⟨h,yh,hu⟩ ⟨f,df,fr⟩
    have b := right j k m n u s (succMem jd) pos ⟨h,(same h).mp yh,hu⟩ ⟨g,tg,gs⟩
    exact ⟨l.1.symm.trans b.1,fun lk v => (l.2 lk v).symm.trans (b.2 lk v)⟩
  exact ⟨g,tg,eq.symm ▸ gs⟩

#print axioms PhysicalChart.equalAtLimit

end IU4102.Native
