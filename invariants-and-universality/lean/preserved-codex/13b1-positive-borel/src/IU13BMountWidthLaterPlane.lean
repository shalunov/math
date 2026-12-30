import IU13BMountWidthImageSelects
import IU13BMountWidthLocalComplete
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

theorem later_plane (tab : SourceTables M P κ ρ E F H K l r)
    (src : Local M P) (bp : Bounds M P) (ls : HasLists M P P)
    (dst : Local M X) (bx : Bounds M X) (kx : M.mem κ X)
    (sel : Los.Selects M X κ) (wr : M.mem M.omega ρ)
    (z : AgreeOn M P X κ κ) :
    ∃ T R N G f, Plane M X κ ρ E F H T R N G ∧
      Elementary M X N f ∧ Constants M X κ G M.omega N f := by
  have fiber := lists_fiber src.toFiniteCore bp ls tab.supp tab.book tab.cylinders tab.complete
  obtain ⟨T,R,N,G,carrier⟩ := actual_carrier X E fiber
  have self : M.sub κ κ := fun _ a => a
  have plane := tab.plane carrier dst bx kx src z self
  obtain ⟨f,co⟩ := plane.constants wr
  exact ⟨T,R,N,G,f,plane,Los.elementary plane (tab.coordinates.agrees z self) sel wr co,co⟩
end Derived
end IU13B1.Neeman
