import IU13BMountNearDuoSheetReaderFront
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
theorem repeat_at_high (m₀ : AtCut e₁ τ w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (gx : M.mem Γ Z) (hx : M.mem νH Z)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (kw : M.mem k M.omega)
    (node : e₁.atoms.node u s t) (ent : Entered e₁ f i (M.succ k) u)
    (reach : ShiftNode e₁ f Γ k s t A u) : Twin e₁ f Γ νH k s t A u := by
  have row := stock.data
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  have mirror := lift_mirrors m₀.arrow m₀.source m₀.target row.d0 row.d2 stock.rz stock.sz
    stock.lz m₀.pay stock.tree gx stock.low hx (m₀.nat kw).1
    (ground_mirrors (e := e₁) agree present kw)
  rw [(m₀.nat M.laws.infinity.1.1).2,m₀.fixed _ om,(m₀.nat kw).2] at mirror
  have pm := image_map m₀.arrow m₀.source m₀.target m₀.types stock.power m₀.pay e₁.pm
  obtain ⟨X,xm,sub,hit,η,H,Sat,C,b,h,eq,rh,ss,lc,pb,hm,sl,truth⟩ := reach
  obtain ⟨m,_,mb⟩ := (e₁.auth u s t).mp node
  have bb := (map_at pm ent.2.2.2).symm.trans (map_at pm pb)
  have lo : Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) :=
    ⟨η,H,Sat,C,b,h,eq,rh,ss,lc,pb,hm,sl,truth,m,bb ▸ mb⟩
  exact ⟨X,xm,sub,hit,lo,mirror _ _ hit xm u lo⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
