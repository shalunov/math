import IU13BMountNearDuoSheetReaderRoundTwo
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000

theorem relative_chart (inc : Inaccessible M δ) (lev : levels M δ W)
    (kd : M.mem κ (M.app W δ)) (ld : M.mem L (M.app W δ))
    (rd : M.mem ρ (M.app W δ)) (ed : M.mem E (M.app W δ)) (kl : M.sub κ L)
    (X : M.obj) :
    ∃ V, M.mem V (M.app W δ) ∧ LowTerms M X κ L ρ E V := by
  have stock := initial_stock inc.2.2.1 inc.2.1 lev
  obtain ⟨U,ud,all⟩ := stock.bounded_chart stock.bounds kd ld rd ed kl
  obtain ⟨V,part⟩ := low_terms M X κ L ρ E
  refine ⟨V,?_,part⟩
  have sub : M.sub V U := by
    intro z zv
    obtain ⟨g,a,D,C,_,ar,m,dc,ac,rfl⟩ := (part z).mp zv
    have gm := m.2.map
    have small : M.mem g (M.app W δ) := Large.Lift.has_tables inc.1.1
      (regular_limit inc.2.2.1 inc.2.1) lev kd ld g (by
        intro p h
        obtain ⟨i,ii,rfl⟩ := gm.1 _ h
        exact ⟨_,_,m.1 _ ii,(gm.2 _ ii).1,rfl⟩)
    exact (all _).mpr ⟨g,a,D,C,small,ar,m,dc,ac,rfl⟩
  exact lev.trans inc.1.1 (at_top _ _) _ (Rule5.rank_power_mem inc lev ud) _
    ((M.laws.power_spec _ _).mpr sub)

end Derived
end IU13B1.Neeman
