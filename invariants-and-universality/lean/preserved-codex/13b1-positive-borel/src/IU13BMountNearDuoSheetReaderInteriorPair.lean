import IU13BMountNearDuoSheetReaderInteriorRank
import IU13BMountNearDuoSheetReaderInwardPair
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
variable {Q Q' H' b' : M.obj}
def Window (M : ZFCModel.{0}) (Q H α C : M.obj) :=
  M.mem M.omega α ∧ M.mem (M.succ α) Q ∧ M.atPair H α C ∧
  ∃ J, RegularCut M Q α J C ∧
    ∀ i, M.mem i (M.succ α) → ∀ y, M.atPair J i y ↔ M.atPair H i y

def CutRanks (M : ZFCModel.{0}) (Q Q' H H' τ ρ β C L : M.obj) :=
  M.mem M.omega τ ∧ M.mem τ β ∧ M.mem β ρ ∧
  Window M Q H β C ∧ Window M Q' H' β C ∧ Window M Q' H' ρ L

theorem HeldRanks.interior (c : HeldRanks M δ X P τ ρ β C L)
    (x : RegularCut M X b H Q) (p : RegularCut M P b' H' Q')
    (dx : M.mem δ b) (dp : M.mem δ b') (lx : Local M X) (lp : Local M P) :
    CutRanks M Q Q' H H' τ ρ β C L := by
  obtain ⟨wt,tb,br,rd,⟨l,w⟩,⟨r,w'⟩,s,h⟩ := c
  have bd := (ord_mem p.hist.ord dp).1 _ rd _ br
  have wb := l.1.1 _ tb _ wt
  have wr := s.1.1 _ br _ wb
  obtain ⟨a,u,j⟩ := below_regular x lx (x.hist.ord.1 _ dx _ bd) wb l w
  obtain ⟨a',u',j'⟩ := below_regular p lp (p.hist.ord.1 _ dp _ bd) wb r w'
  obtain ⟨a'',u'',j''⟩ := below_regular p lp (p.hist.ord.1 _ dp _ rd) wr s h
  exact ⟨wt,tb,br,⟨wb,u,a,j⟩,⟨wb,u',a',j'⟩,wr,u'',a'',j''⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


