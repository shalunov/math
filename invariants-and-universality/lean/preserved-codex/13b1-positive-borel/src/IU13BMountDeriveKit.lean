import IU13BMountDeriveSquares
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

structure Kit (M : ZFCModel.{0}) (X Y j κ ρ I J D A E F H : M.obj) : Prop where
  core : FiniteCore M X
  elem : Elementary M X Y j
  trans : M.isTrans Y
  crit : M.mem κ X
  small : M.isTrans κ
  big : M.isTrans ρ
  below : M.sub ρ (M.app j κ)
  sq : M.Product κ κ I
  sq' : M.Product ρ ρ J
  tri : M.Product I κ D
  tri' : M.Product J ρ A
  unary : Table M X j κ ρ E
  pair : Table M X j I J F
  row : Table M X j D A H

variable (w₀ : Kit M X Y j κ ρ I J D A E F H)
include w₀

theorem Kit.normal : OrderProjection M κ ρ F H := by
  have tx := w₀.core.trans
  have below := w₀.below
  refine ⟨w₀.small,w₀.big,?_,?_,?_⟩
  · intro S C sc law a b al bl
    exact (w₀.pair.pair w₀.sq' sc tx al bl).trans (under_order w₀.elem w₀.core w₀.trans
      w₀.crit (w₀.pair.edge sc tx).1 law a b (below _ al) (below _ bl))
  · intro S C sc
    obtain ⟨U,u⟩ := M.relate κ κ (M.env S) (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
    change M.Rel κ κ U (fun x y => M.atPair S y x) at u
    have ui : M.sub U I := fun x m => (w₀.sq _).mpr (u.1 x m)
    have uv := (w₀.pair.map.2 _ ((M.laws.power_spec _ _).mpr ui)).2
    have law := under_swap w₀.elem w₀.core w₀.trans w₀.crit (w₀.pair.edge sc tx).1
      (w₀.pair.edge uv tx).1 u.2
    refine ⟨_,_,uv,u.2,?_⟩
    intro a b al bl
    exact (w₀.pair.pair w₀.sq' uv tx al bl).trans ((law _ _ (below _ al) (below _ bl)).trans
      (w₀.pair.pair w₀.sq' sc tx bl al).symm)
  · intro S C U V sc uv law a b al bl
    have z := under_projection w₀.elem w₀.core w₀.trans w₀.crit (w₀.pair.edge sc tx).1
      (w₀.row.edge uv tx).1 law
    refine (w₀.pair.pair w₀.sq' sc tx al bl).trans ((z _ _ (below _ al) (below _ bl)).trans ?_)
    refine exists_congr fun c => and_congr_right fun ca => ?_
    exact (w₀.row.row w₀.sq' w₀.tri' uv tx (triple_in al bl (w₀.big _ al _ ca))).symm

end Derived
end IU13B1.Neeman
