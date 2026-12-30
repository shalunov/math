import IU13BMountNearDuoSheetReaderCert
import IU13BMountNearDuoSheetReaderFuture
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
variable {r₂ r₃ : Loom.GStarRound M}

def OnImage (e₁ : Equipped a₁ Tree Subtype High Cap) (f P : M.obj)
    (r₂ r₃ : Loom.GStarRound M) :=
  Scene M P M.empty M.omega (M.app f δ) (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) r₃.w r₂.u
    (M.succ (M.succ r₃.k)) (M.succ (M.succ r₂.k)) r₂.k r₂.s r₂.t

theorem on_image (m : AtCut e₁ d u R Z P f) (marks : M.mem a₁.marks Z)
    (power : M.mem (M.power a₁.codes) Z) (law : Future e₁ E₀ f P)
    (now : ImageTurn p₀ I₀ E₀ f y r₂) (cert : ImageCert e₁ f r₃.k r₃.w)
    (pred : Loom.GStarPred M r₂.k r₃.k r₂.t r₃.t)
    (edge : M.atPair (M.app f e₁.atoms.exceeds) r₂.u r₃.w) : OnImage e₁ f P r₂ r₃ := by
  have pay := (m.arrow.1.2 _ m.pay).1
  have mk := (m.arrow.1.2 _ marks).1
  have pm := image_map m.arrow m.source m.target m.types power m.pay e₁.pm
  obtain ⟨_,_,start⟩ := identified m.target pay mk pm cert.registered cert.blank
  obtain ⟨_,kw,tm,ut,ar,_,_,sm,_,node,_⟩ := now.legal
  obtain ⟨sx,tx,here⟩ := identified m.target pay mk pm ut node
  have sw := M.laws.infinity.1.2
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx]
    exact (m.nat (sw _ (sw _ M.laws.infinity.1.1))).2
  rw [bit] at sm
  exact law _ now.accepted ut _ cert.registered _ (sw _ pred.1) _ (sw _ (sw _ pred.1))
    rfl cert.arity cert.high cert.cap start edge _ kw _ (sw _ kw) _ (sw _ (sw _ kw))
    rfl rfl ar _ sx _ tx sm tm here
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
