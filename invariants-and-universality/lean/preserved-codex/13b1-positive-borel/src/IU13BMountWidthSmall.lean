import IU13BMountWidthBound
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

variable (src : Extended M X α W' Y j κ ρ E F H K l r T R P G f)
    (inc : Inaccessible M δ) (lev : levels M δ W)
    (ad : M.mem α δ) (same : M.app W' α = M.app W α)
    (into : M.sub (M.app W δ) X)

include src inc lev ad same into

theorem Extended.local_rank
    (small : M.mem L (M.app W δ)) (tr : M.isTrans L) (kl : M.sub κ L) :
    M.mem (M.app f L) (M.app W δ) := by
  have stock := initial_stock inc.2.2.1 inc.2.1 lev
  have old : M.sub (M.app W' α) (M.app W δ) := by
    rw [same]
    exact lev.mono inc.1.1 (at_top _ _) ad
  have tables := src.source.tables
  have agree : AgreeOn M (M.app W δ) X κ L := by
    intro g sub
    exact ⟨into _,fun _ => Large.Lift.has_tables inc.1.1 (regular_limit inc.2.2.1 inc.2.1) lev
      (old _ tables.crit) small g sub⟩
  obtain ⟨V,vy,w⟩ := stock.bounded_chart stock.bounds (old _ tables.crit) small
    (old _ tables.supp) (old _ tables.unary) kl
  have w' := agrees_chart w agree
  have lx := into _ small
  have sub := low_sub src.plane.terms w' (src.plane.loc.trans _ lx)
  have win := src.plane.window lx src.source.regular.2.1 (src.constants.values _ lx)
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
