import IU13BMountDeriveRankIssuer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
variable (h₀ : RankIssuer M α W Y j κ ρ E F H K l r)
include h₀

theorem RankIssuer.agree (inc : M.sub (M.app W α) X) (low : M.mem L (M.app W α)) :
    AgreeOn M (M.app W α) X κ L := by
  obtain ⟨D,prod⟩ := M.cartesian κ L
  have square := limit_rank_product_object h₀.cut h₀.hierarchy h₀.tables.crit low prod
  intro f sub
  refine ⟨inc _,fun _ => ?_⟩
  apply rank_subset_mem h₀.hierarchy square
  exact fun p pf => (prod p).mpr (sub p pf)

theorem RankIssuer.extend (cf : M.Cofinality θ θ) (levels' : levels M θ V)
    (inc : M.sub (M.app W α) (M.app V θ)) (kt : M.mem κ θ) :
    ∃ T R P G f, Plane M (M.app V θ) κ ρ E F H T R P G ∧
      Elementary M (M.app V θ) P f ∧ Constants M (M.app V θ) κ G M.omega P f := by
  have wt := cf.1.1.1 _ kt _ h₀.strong.2.1
  have src := initial_stock h₀.cut.2.2.1 h₀.cut.2.1 h₀.hierarchy
  have dst := initial_stock cf wt levels'
  have fiber := lists_fiber src.toFiniteCore src.bounds src.lists h₀.tables.supp h₀.tables.book
    h₀.tables.cylinders h₀.tables.complete
  obtain ⟨T,R,P,G,carrier⟩ := actual_carrier (M.app V θ) E fiber
  have same := h₀.agree inc h₀.tables.crit
  have self : M.sub κ κ := fun _ a => a
  have plane := h₀.tables.plane carrier dst.toLocal dst.bounds (inc _ h₀.tables.crit) src.toLocal same self
  obtain ⟨f,el,co⟩ := Los.initial_embedding cf wt levels' kt plane
    (h₀.tables.coordinates.agrees same self) h₀.regular.2.1
  exact ⟨T,R,P,G,f,plane,el,co⟩

end Derived
end IU13B1.Neeman
