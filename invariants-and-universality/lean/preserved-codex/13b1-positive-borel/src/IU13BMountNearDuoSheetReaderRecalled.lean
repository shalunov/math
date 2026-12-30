import IU13BMountNearDuoSheetReaderRevisitInitial
import IU13BMountNearDuoSheetReaderArchiveRanks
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
def IssuedFrom (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table P n k s t w τ H : M.obj) :=
  ∃ μ V, StageRoom M δ θ μ V P ∧ PadData e₁ Γ νH Catalog Table (M.app V μ) ∧
    ((n = M.empty ∧ k = M.empty ∧ H = M.empty ∧ P = M.app V μ ∧
      ∃ d x a b R X f, ∃ r : Loom.GStarRound M,
        Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = k ∧ r.s = s ∧ r.t = t ∧
        StageLevel p₀ I₀ E₀ d r.u R (M.app V μ) X f ∧
        ReadyReply e₁ νH k M.empty s t r.u d x τ w a b) ∨
     (n ≠ M.empty ∧ ∃ f d u R i x y,
        StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f ∧ M.mem d τ ∧
        M.Map H k (M.app f Γ) ∧ M.mem (M.ordered (M.ordered s t) H) (M.app f Tree) ∧
        Returned e₁ f Catalog k s t H i x y τ w))

theorem IssuedFrom.source (located : IssuedFrom p₀ I₀ E₀ Γ Catalog Table P n k s t w τ H) :
    AtSource p₀ Γ Catalog P n k s t w τ := by
  obtain ⟨μ,V,room,_,blue⟩ := located
  rcases blue with ⟨eq,_,_,same,d,x,a,b,R,X,f,r,turn,start,ek,es,et,_,ans⟩ |
    ⟨nz,f,d,u,R,i,x,y,st,dt,vm,node,ans⟩
  · exact ⟨ans.1.inc.2.1,μ,V,room,.inl ⟨eq,same,d,x,a,b,r,turn,start,ek,es,et,ans⟩⟩
  exact ⟨(ord_mem a₁.inc.1.1 ans.small).1 _ dt _ st.cut.strong.2.1,μ,V,room,
    .inr ⟨nz,f,d,u,R,_,H,i,x,y,st.returns,vm,node,ans⟩⟩

def FileAt (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table X f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ ξ P β C B H, MarkedReply e₁ r.k r.w ξ ∧
      IssuedFrom p₀ I₀ E₀ Γ Catalog Table P j r.k r.s r.t r.w ξ H ∧ CommonCut M δ i P X ξ β C B

theorem FileAt.archive (log : FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ n i) :
    Archived p₀ Γ Catalog X f h₀ n i := by
  intro j jn
  obtain ⟨r,t,ξ,P,β,C,B,_,mark,src,cut⟩ := log _ jn
  exact ⟨r,t,ξ,P,β,C,B,mark,src.source,cut⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
