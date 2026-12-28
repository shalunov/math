import IU13BRunObstruction

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

/-- The rank room used for the derived measure, separated from
the subsequent reflection of membership formulas. -/
structure Domain (M : ZFCModel.{0}) (X N j κ : M.obj) : Prop where
  source : M.isTrans X
  target : M.isTrans N
  elem : Elementary M X N j
  ord : M.Ordinal κ
  point : M.mem κ X
  fixed : ∀ i, M.mem i κ → M.app j i = i
  sets : ∀ A, M.sub A κ → M.mem A X
  maps : ∀ f, (∀ t, M.mem t f → ∃ x y, M.mem x κ ∧ M.sub y κ ∧ t = M.ordered x y) → M.mem f X

theorem domain (d₀ : Inaccessible M δ) (k : M.mem κ δ) (c : M.Card κ)
    (v : levels M (M.succ δ) H) (tn : M.isTrans N)
    (e : Elementary M (M.app H (M.succ δ)) N j)
    (fix : ∀ i, M.mem i κ → M.app j i = i) :
    Domain M (M.app H (M.succ δ)) N j κ := by
  have o := next_ordinal d₀.1.1
  have m := at_top M δ
  have ic : M.InfiniteCard δ := ⟨d₀.1,.inr d₀.2.1⟩
  obtain ⟨a,i,u⟩ := larger ic k
  have ha := below_top (o.1 _ m _ i)
  have sub := v.ordinals o (below_top (o.1 _ m _ k))
  have cover {Y} (w : M.sub Y κ) : M.mem Y (M.app H a) :=
    (v.2 _ ha _).mpr ⟨κ,u,fun x l => sub _ (w x l)⟩
  refine ⟨v.trans o (at_top _ _),tn,e,c.1,v.ordinals o (at_top _ _) _ (o.1 _ m _ k),fix,
    fun _ w => v.sub_top o ha _ (cover w),?_⟩
  intro f h
  apply v.sub_top o (below_top m) f
  apply Emb.small_product_subset v o ic (below_top m) i
  intro t ht
  obtain ⟨x,y,w,r,rfl⟩ := h t ht
  exact ⟨x,y,v.ordinals o ha _ ((ord_mem d₀.1.1 i).1 _ u _ w),cover r,rfl⟩

end IU13B1.Derived
