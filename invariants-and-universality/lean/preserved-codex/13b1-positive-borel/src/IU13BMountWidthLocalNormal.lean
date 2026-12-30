import IU13BMountWidthLocalKit
import IU13BMountWidthLocalReverse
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
open Arena.Policies.NodeCode.Witness.Near.Branch.Duo.Sheet.Reader
variable (w₀ : LocalKit M P X Y j κ ρ I J D A E F H)
include w₀

theorem LocalKit.normal : OrderProjection M κ ρ F H := by
  have below := w₀.below
  refine ⟨w₀.small,w₀.big,?_,?_,?_⟩
  · intro S C sc law a b al bl
    exact (w₀.pair.pair w₀.sq' sc al bl).trans (under_order w₀.elem w₀.source.toFiniteCore w₀.trans
      w₀.crit (w₀.pair.edge sc).1 law a b (below _ al) (below _ bl))
  · intro S C sc
    obtain ⟨U,ux,ui,u⟩ := local_reverse w₀.source w₀.crit w₀.square (w₀.pair.edge sc).1 w₀.sq
    have uv := w₀.pair.apply ux ui
    have law := under_swap w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit (w₀.pair.edge sc).1
      (w₀.pair.edge uv).1 u
    refine ⟨_,_,uv,u,?_⟩
    intro a b al bl
    exact (w₀.pair.pair w₀.sq' uv al bl).trans ((law _ _ (below _ al) (below _ bl)).trans
      (w₀.pair.pair w₀.sq' sc bl al).symm)
  · intro S C U V sc uv law a b al bl
    have z := under_projection w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit (w₀.pair.edge sc).1
      (w₀.row.edge uv).1 law
    refine (w₀.pair.pair w₀.sq' sc al bl).trans ((z _ _ (below _ al) (below _ bl)).trans ?_)
    refine exists_congr fun c => and_congr_right fun ca => ?_
    exact (w₀.row.row w₀.sq' w₀.tri' uv (triple_in al bl (w₀.big _ al _ ca))).symm

theorem LocalKit.full : M.atPair E κ ρ := by
  have v : M.sub κ κ := fun _ l => l
  have eq := M.laws.ext (M.app E κ) ρ (fun i =>
    (w₀.unary.read κ w₀.crit v i).trans (and_iff_left_of_imp (w₀.below i)))
  exact eq ▸ w₀.unary.apply w₀.crit v
end Derived
end IU13B1.Neeman
