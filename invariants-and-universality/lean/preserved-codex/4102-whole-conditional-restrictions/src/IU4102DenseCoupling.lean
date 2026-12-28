import IU4102PrefixCoupling
import IU4102RelativeImage
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ D P u v r x s A Y Z d T : V}
variable {e : V}

theorem PrefixCoupling.enough (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (pc : PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P)
    (ka : k ∈ a) (dense : DenseOverSplit w k V₀ V₁ D D₀ D₂) :
    ∀ r d, r ∈ P → d ∈ w → ∃ s y, s ∈ P ∧ SameWord r s d ∧ val v s y ∧ Passes w D y := by
  intro r d rp dw
  obtain ⟨_,x,s,A,Y,Z,rx,rs,xa,sy,sz,pre,one,two⟩ := (pc _).mp rp
  obtain ⟨t,Y',Z',gt,st,pass,ty,tz,lft,rgt⟩ := dense _ _ _ _ sy sz one two dw
  have ny := (full.keep _ _ _ _ _ _ _ sy sz ty tz dw st).1
  obtain ⟨B,bx,low,close⟩ := chart.nearHybrid H ha bank ka (typed chart.fn xa).2
    (typed full.graphs.1 ty).2 pre ny
  obtain ⟨y,yb,xy⟩ := (chart.openCylinder H hw num bank xa bx d).mp close
  obtain ⟨q,qy,qt⟩ := prod.pair _ _ (typed chart.fn yb).1 gt
  exact ⟨q,t,(pc _).mpr ⟨(typed prod.fst qy).1,y,t,B,Y',Z',qy,qt,yb,ty,tz,
    fun _ h f => (low _ h f).symm,lft,rgt⟩,
    (prod.prefixEq _ _ _ _ _ _ _ rx rs qy qt dw).mpr ⟨xy,st⟩,qt,pass⟩

#print axioms PrefixCoupling.enough
end IU4102.Native
