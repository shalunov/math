import IU13BMountNearDuoSheetReaderRankChain
import IU13BMountWidthBoundedPlane
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
open IU13B1.Neeman.Derived

open IU16410.ZFCModel.Bank13B2

theorem RankChain.bound (inc : Inaccessible M δ) (c : RankChain M δ D R)
    (kd : M.mem k δ) (sub : M.sub A k) (gm : M.Map g A X)
    (small : ∀ i, M.mem i A → M.mem (M.app g i) R) :
    ∃ L, M.mem L R ∧ M.isTrans L ∧ M.sub k L ∧ ∀ i, M.mem i A → M.mem (M.app g i) L := by
  obtain ⟨U,hU⟩ := M.relate A δ (push D (push g (M.env R)))
    (fun u => ∃ x L, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) (u 1) L ∧
      M.mem L (u 4) ∧ M.mem x L) (by sets16410)
  change M.Rel A δ U (fun i b => ∃ x L, M.atPair g i x ∧ M.atPair D b L ∧ M.mem L R ∧ M.mem x L) at hU
  obtain ⟨t,tm,read⟩ := select hU (by
    intro i ia
    obtain ⟨b,hb,L,lr,hit,xl⟩ := c.2 _ (small _ ia)
    exact ⟨_,hb,_,L,(gm.2 _ ia).2,hit,lr,xl⟩)
  obtain ⟨a,ad,bound⟩ := small_bound inc ⟨k,kd,sub_bound sub⟩ tm
  obtain ⟨β,bd,kb,ab⟩ := IU13B1.Dom.above_both inc kd ad
  obtain ⟨L,lr,_,tr,low,mono⟩ := c.1 _ bd
  have ob := ord_mem inc.1.1 bd
  refine ⟨L,lr,tr,fun i ik => low _ (ob.1 _ kb _ ik),?_⟩
  intro i ia
  obtain ⟨x,B,y,v,br,h⟩ := read i ia
  rw [map_at gm y]
  exact mono _ (tm.2 _ ia).1 (ob.1 _ ab _ (bound _ ia)) _ br v _ h

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
