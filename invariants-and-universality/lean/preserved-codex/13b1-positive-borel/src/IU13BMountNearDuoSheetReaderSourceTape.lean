import IU13BMountNearDuoSheetReaderTrackPad
import IU13BMountNearDuoSheetReaderPadAgree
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

def OddSource (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ Catalog X k s t v ξ : M.obj) :=
  ∃ μ V P f d u R L H i x y,
    StageRoom M δ θ μ V P ∧ Returns e₁ d u R (M.app V μ) P f L ∧
    M.Map H k (M.app f Γ) ∧ M.mem (M.ordered (M.ordered s t) H) (M.app f Tree) ∧
    Returned e₁ f Catalog k s t H i x y ξ v ∧ AgreeOn M P X ξ ξ

theorem OddSource.carry (old : OddSource e₁ Γ Catalog X k s t v ξ)
    (same : AgreeOn M X Z ξ ξ) : OddSource e₁ Γ Catalog Z k s t v ξ := by
  obtain ⟨μ,V,P,f,d,u,R,L,H,i,x,y,room,path,vm,hit,ans,old⟩ := old
  exact ⟨μ,V,P,f,d,u,R,L,H,i,x,y,room,path,vm,hit,ans,fun g a => (old _ a).trans (same _ a)⟩

def SourceTape (p₀ : Policy e₁ Clock νH) (Γ Catalog X f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ ξ, M.mem ξ i ∧ MarkedReply e₁ r.k r.w ξ ∧ OddSource e₁ Γ Catalog X r.k r.s r.t r.w ξ

theorem SourceTape.marks (s : SourceTape p₀ Γ Catalog X f h₀ n i) :
    MarkedTape p₀ f h₀ n i := by
  intro j jn
  obtain ⟨r,slot,ξ,lt,m,_⟩ := s _ jn
  exact ⟨r,slot,ξ,lt,m⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
