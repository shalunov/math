import IU13BMountWidthRelativeChart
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

structure BoundedPlane (M : ZFCModel.{0}) (δ W X κ ρ E F H T R P G f : M.obj) : Prop where
  inc : Inaccessible M δ
  lev : levels M δ W
  plane : Plane M X κ ρ E F H T R P G
  arrow : Elementary M X P f
  constants : Constants M X κ G M.omega P f
  omega : M.mem M.omega ρ
  below : M.mem κ δ
  support : M.mem ρ δ
  unary : M.mem E (M.app W δ)
  dx : M.mem δ X

variable (src : BoundedPlane M δ W X κ ρ E F H T R P G f)
include src

theorem BoundedPlane.local_rank (lx : M.mem L X) (small : M.mem L (M.app W δ))
    (tr : M.isTrans L) (kl : M.sub κ L) :
    M.mem (M.app f L) (M.app W δ) := by
  have inc := src.inc
  have lev := src.lev
  have ord := lev.ordinals inc.1.1 (at_top _ _)
  obtain ⟨V,vy,w'⟩ := relative_chart inc lev (ord _ src.below) small
    (ord _ src.support) src.unary kl X
  have sub := low_sub src.plane.terms w' (src.plane.loc.trans _ lx)
  have win := src.plane.window lx src.omega (src.constants.values _ lx)
  obtain ⟨I,im,ig⟩ := IU13B.ModelBT.Wadge.restrict_map src.plane.map sub
  have val p (pv : M.mem p V) : M.app G p = M.app I p := map_at src.plane.map (ig _ (im.2 _ pv).2)
  have ir : M.Map I V (M.app f L) := by
    refine ⟨im.1,?_⟩
    intro p pv
    exact ⟨(win _).mpr ⟨p,(w' p).mp pv,val _ pv⟩,(im.2 _ pv).2⟩
  have onto : M.Onto I V (M.app f L) := by
    intro x xl
    obtain ⟨p,u,rfl⟩ := (win _).mp xl
    have pv := (w' p).mpr u
    exact ⟨p,pv,(val _ pv).symm⟩
  exact Rule5.transitive_image_rank inc lev vy ir onto (src.arrow.map_trans src.plane.trans lx tr)


end Derived
end IU13B1.Neeman
