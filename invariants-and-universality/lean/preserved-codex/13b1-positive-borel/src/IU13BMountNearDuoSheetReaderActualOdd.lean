import IU13BMountNearDuoSheetReaderOlderPlane
import IU13BMountNearDuoSheetReaderArchived
import IU13BMountNearDuoSheetReaderIssueRegistered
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
variable {N : M.obj} {r₃ : Loom.GStarRound M}

def OddMove (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f X P τ β C B i b : M.obj) (r₁ r₃ : Loom.GStarRound M) :=
  ∃ ρ L Y j l t A N g, M.mem ρ δ ∧ M.mem β ρ ∧ M.mem L X ∧ M.mem Y X ∧ M.mem j X ∧
    M.mem l C ∧ M.mem t C ∧ M.mem A C ∧ M.mem r₁.u L ∧ Encloses M X M.omega ρ L ∧
    Diagram M X M.omega C B Y j τ ρ L l t ∧ RelativeMap M C B Y j τ ρ L l t ∧
    Landed M P X C Y j τ ρ (M.app f (M.app W δ)) l t L N g ∧
    M.mem r₁.u (M.app j A) ∧ M.mem r₁.u (M.app g A) ∧
    Column M B b (M.app a₁.enc M.empty) (key a₁ r₁.k) (M.app e₁.payload r₃.w) A ∧
    AgreementTests M X δ C τ j L ρ i ∧
    ∃ z D S, PairRanks M δ i X N L ρ z D S

theorem actual_odd
    (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (old : StageRoom M δ θ α F P)
    (register : RegStock M P δ)
    (cut : CommonCut M δ i P X τ β C B) (wt : M.mem M.omega τ)
    (law : IssuerAt e₁ X i τ r₃.w r₁.u r₁.k b) :
    OddMove e₁ f X P τ β C B i b r₁ r₃ := by
  obtain ⟨ρ,rd,L,lx,Y,yx,j,jx,l,lc,t,tc,A,ac,J,_,br,ul,hit,ja,uj,col,encl,tests⟩ :=
    law _ cut.bound cut.between cut.right _ cut.cx _ cut.bx cut.wc' cut.wb'
  obtain ⟨arrow,N,g,land⟩ := older_plane now old cut wt rd lx yx jx lc tc hit
  rw [←map_at arrow.elem.1 ja] at uj
  have ug := (land.read _ ac _ ul).mpr uj
  have ranks := land.ranks register old.work.loc.trans
    cut.between cut.bound cut.left cut.cp cut.wc arrow (ord_mem a₁.inc.1.1 rd) tests
  exact ⟨ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,ranks⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

