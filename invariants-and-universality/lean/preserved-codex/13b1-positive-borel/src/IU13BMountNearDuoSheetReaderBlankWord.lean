import IU13BMountNearDuoSheetReaderAcrossReply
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
theorem blank_word (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (blank : M.mem (Policies.blank M) Tree) (zero : r₁.k = M.empty) :
    LiftedWord p₀ I₀ E₀ Γ Catalog Table d u R μ V X f i r₁ M.empty := by
  have m := now.valid.stage.cut
  have k := now.valid.stage.kit
  have b := now.valid.book
  have node := m.node k.under k.stock.data.d11 k.stock.power b.image b.node
  obtain ⟨H,hm,_,hn,η,J,Sat,L',B',g',eq',rh,ss,lc,pb,gm,sl,truth⟩ :=
    now.valid.empty_reach blank zero Γ
  have pm := image_map m.arrow m.source m.target m.types k.stock.power m.pay e₁.pm
  have same := (map_at pm pb).symm.trans (map_at pm b.image.2.2.2)
  obtain ⟨m',_,hit⟩ := (e₁.auth _ _ _).mp b.node
  exact ⟨now.valid.stage,now.room,data,b.image,node,H,_,_,hm,fun _ h => (M.laws.empty_spec _ h).elim,
    rfl,rfl,hn,η,J,Sat,L',B',g',eq',rh,ss,lc,pb,gm,sl,truth,m',by rwa [same]⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

