import IU13BMountNearDuoSheetReaderGroundReply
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
theorem image_reply (linked : Attached e₁) (stable : Stable a₁)
    (m₀ : AtCut e₁ τ w R Z P f) (rank : M.mem (M.app W δ) Z)
    (codes : M.mem a₁.codes Z) (dx : M.mem δ Z) (fx : M.mem p₀.filter Z)
    (fix : M.app f δ = δ) (under : Under a₁ τ)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (mk : M.atPair a₁.marks (M.ordered M.empty M.empty) m) :
    ReplyLaw M P (M.app f (M.app W δ)) (M.app f a₁.codes) δ (M.app f e₁.atoms.types)
      (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity) (M.app f e₁.payload)
      (M.app f e₁.atoms.subtype) (M.app f p₀.filter) (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) m := by
  have qw := M.laws.infinity.1.2 _ kw
  have nw := M.laws.infinity.1.2 _ qw
  obtain ⟨pr,zr⟩ := full.1.small m₀.below m₀.strong
  have kr := fixed_key stable m₀.below m₀.strong qw
  have mr := (under _ _ mk).2
  have h := lift_replyLaw m₀.arrow m₀.source m₀.target rank codes dx m₀.types m₀.dom m₀.arity
    m₀.pay m₀.subtype fx (m₀.nat nw).1 (m₀.rank _ pr) (m₀.rank _ zr) (m₀.rank _ kr) (m₀.rank _ mr)
    (ground_reply linked p₀ kw full mk)
  rwa [fix,(m₀.nat nw).2,m₀.fixed _ pr,m₀.fixed _ zr,m₀.fixed _ kr,m₀.fixed _ mr] at h
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
