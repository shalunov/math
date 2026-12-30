import IU13BMountWidthReadDigits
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
open RankSets
theorem mixed_agree (a : Inaccessible M α) (v : levels M α V)
    (ka : M.mem κ α) (lx : M.mem L (M.app V α))
    (sub : M.sub (M.app V α) X) (sub' : M.sub (M.app V α) Q) :
    AgreeOn M X Q κ L := by
  obtain ⟨D,prod⟩ := M.cartesian κ L
  have square := limit_rank_product_object a v (v.ordinals a.1.1 (at_top _ _) _ ka) lx prod
  intro f small
  have fx := rank_subset_mem v square (show M.sub f D from fun p pf => (prod p).mpr (small p pf))
  exact ⟨fun _ => sub' _ fx,fun _ => sub _ fx⟩

theorem mixed_plane (tab : SourceTables M X κ ρ E F H K l r)
    (src : Stocked M X)
    (cf : M.Cofinality θ θ) (lev : levels M θ W) (kt : M.mem κ θ)
    (wk : M.mem M.omega κ) (wr : M.mem M.omega ρ)
    (z : AgreeOn M X (M.app W θ) κ κ) :
    ∃ T R P G f, Plane M (M.app W θ) κ ρ E F H T R P G ∧
      Elementary M (M.app W θ) P f ∧ Constants M (M.app W θ) κ G M.omega P f := by
  have wt := cf.1.1.1 _ kt _ wk
  have dst := initial_stock cf wt lev
  have fiber := lists_fiber src.toFiniteCore src.bounds src.lists tab.supp tab.book
    tab.cylinders tab.complete
  obtain ⟨T,R,P,G,carrier⟩ := actual_carrier (M.app W θ) E fiber
  have self : M.sub κ κ := fun _ a => a
  have plane := tab.plane carrier dst.toLocal dst.bounds (lev.ordinals cf.1.1 (at_top _ _) _ kt)
    src.toLocal z self
  obtain ⟨f,el,co⟩ := Los.initial_embedding cf wt lev kt plane
    (tab.coordinates.agrees z self) wr
  exact ⟨T,R,P,G,f,plane,el,co⟩
end Derived
end IU13B1.Neeman
