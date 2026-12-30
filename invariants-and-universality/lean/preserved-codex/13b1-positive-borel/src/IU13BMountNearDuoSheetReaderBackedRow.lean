import IU13BMountNearDuoSheetReaderBankChoice
import IU13BMountNearDuoSheetReaderCertificatePack
import IU13BMountNearDuoSheetReaderBoundedKey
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
variable {A₂ D₂ Q Q' H' N : M.obj}
def BackedRow (M : ZFCModel.{0}) (A₂ D₂ δ X P Q Q' W H H' τ η k : M.obj) :=
  ∃ row u ρ B β C L, UnderRank M A₂ D₂ row ∧ UnderRank M A₂ D₂ β ∧
    UnderRank M A₂ D₂ C ∧ UnderRank M A₂ D₂ L ∧
    row = M.ordered (M.ordered u B) ρ ∧
    BoundRow M Q Q' W H H' τ η k row ∧
    M.mem M.omega τ ∧ M.mem ρ δ ∧ CommonCut M δ ρ X P τ β C B ∧
    M.mem L P ∧ Encloses M P M.omega ρ L

variable {X₂ B₂ f₂ : M.obj}
theorem CertifiedEntry.backed (fold : Counted M X₂ A₂ B₂ f₂)
    (loc : Local M D₂)
    (cutX : RegularCut M X b H Q) (cutP : RegularCut M P α H' Q')
    (db : M.mem δ b) (db' : M.mem δ α)
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ μ V X)
    (kp : M.mem (M.app f (M.app W δ)) Q')
    {packet : M.obj} (r : UnderRank M A₂ D₂ packet)
    (hit : CertifiedEntry M δ X P (M.app f (M.app W δ)) N g τ η Q (M.app g Q) packet) :
    ∃ k, BackedRow M A₂ D₂ δ X P Q Q' (M.app g Q) H H' τ η k ∧
      ∀ x, M.mem x Q → M.app k x = M.app g x := by
  obtain ⟨row,h,ρ,B,β,C,L,Y,j,l,t,rfl,eq,e,m,_,_,rfl,rfl,_,_,_,_,_,_,lp,_,_,encl,_⟩ := hit
  obtain ⟨ra,u'⟩ := fold.split_rank loc.trans r
  obtain ⟨la,u''⟩ := fold.split_rank loc.trans u'
  obtain ⟨ba,ca⟩ := fold.split_rank loc.trans u''
  obtain ⟨k,br,same⟩ := Entry.genuine cutX cutP db db' stage room old kp e
  exact ⟨k,⟨row,h,ρ,B,β,C,L,ra,ba,ca,la,eq,br,m.1,m.2.1,m.2.2.2.2.1.2.2.2.2,lp,encl⟩,same⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


