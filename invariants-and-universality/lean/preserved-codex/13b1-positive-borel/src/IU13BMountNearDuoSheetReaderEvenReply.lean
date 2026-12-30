import IU13BMountNearDuoSheetReaderDock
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
variable {r₂ : Loom.GStarRound M}

def EvenReply (e₁ : Equipped a₁ Tree Subtype High Cap) (X P f C B β d w u k x p : M.obj) :=
  ∃ ρ L Y j l t R N g, M.mem ρ δ ∧ M.mem β ρ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem l C ∧ M.mem t C ∧ M.mem R C ∧
    M.mem w L ∧ RelativeMap M C B Y j d ρ L l t ∧
    Diagram M P M.omega C B Y j d ρ L l t ∧
    Landed M X P C Y j d ρ (M.app f (M.app W δ)) l t L N g ∧
    M.mem w (M.app j R) ∧ M.mem w (M.app g R) ∧
    Link M (M.app f a₁.codes) d (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) (M.app e₁.payload x) R ∧
    M.sub R (M.app W δ) ∧ ∀ v, M.mem v R → M.atPair e₁.atoms.subtype v u ∧
      WitnessedReply e₁ u d x k p v

theorem even_reply (dst : LocalStage M X) (src : LocalStage M P)
    (choice : Los.Selects M X i) (large : Sheltered M X δ) (small : Sheltered M P δ)
    (ranks : PairRanks M δ i X P L η β A B)
    (lx : M.mem L X) (reg : M.sub η L) (td : M.mem τ i)
    (linked : Attached e₁) (path : Returns e₁ τ w R Z P f L)
    (kw : M.mem r₂.k M.omega) (book : Booked e₁ f' r₂ i)
    (cut : Shorter e₁ r₂.k r₂.u i x)
    (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query) (al : M.mem A L)
    (stock : Cut.LocalStock M P)
    (iss : Issue M P M.omega δ A B β i v (M.app f a₁.codes) (M.succ (M.succ r₂.k))
      p (M.app a₁.enc M.empty) (key a₁ (M.succ r₂.k)) (M.app e₁.payload x)) :
    EvenReply e₁ X P f A B β i v r₂.u r₂.k x p := by
  obtain ⟨ρ,rd,L',lu,Y,yu,j,ju,l,lc,t,tc,C,ca,J,_,br,vl,h,jr,vj,link⟩ := iss
  obtain ⟨arrow,N,g,ok⟩ := dock dst src stock choice large small path ranks lx reg td rd lu yu ju lc tc h
  rw [←map_at arrow.elem.1 jr] at vj
  have vg := (ok.read _ ca _ vl).mpr vj
  exact ⟨ρ,L',Y,j,l,t,C,N,g,rd,br,lu,yu,ju,lc,tc,ca,vl,arrow,h,ok,vj,vg,link,
    replies_on_rank linked path kw book cut full al ca link⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
