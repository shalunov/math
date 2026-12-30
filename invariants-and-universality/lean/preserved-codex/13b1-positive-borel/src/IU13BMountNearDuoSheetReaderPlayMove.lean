import IU13BMountNearDuoSheetReaderAnswerAt
import IU13BMountNearDuoSheetReaderBlankWord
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
def ReadMove (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  ∃ r₃ : Loom.GStarRound M, ∃ τ b P β C B H,
    SelectedEntry p₀ f X h₀ r₁ r₃ i τ ∧ IssuedFrom p₀ I₀ E₀ Γ Catalog Table P r₁.l r₃.k r₃.s r₃.t r₃.w τ H ∧
    CommonCut M δ i P X τ β C B ∧
    AcrossCovers a₁ (M.succ (M.succ r₃.k)) b (Face.oneDown Branch.query) ∧
    ∃ ρ L Y j l t A N g, M.mem ρ δ ∧ M.mem β ρ ∧ M.mem L X ∧ M.mem Y X ∧ M.mem j X ∧
    M.mem l C ∧ M.mem t C ∧ M.mem A C ∧ M.mem r₁.u L ∧ Encloses M X M.omega ρ L ∧
    Diagram M X M.omega C B Y j τ ρ L l t ∧ RelativeMap M C B Y j τ ρ L l t ∧
    Landed M P X C Y j τ ρ (M.app f (M.app W δ)) l t L N g ∧
    M.mem r₁.u (M.app j A) ∧ M.mem r₁.u (M.app g A) ∧
    Column M B b (M.app a₁.enc M.empty) (key a₁ r₁.k) (M.app e₁.payload r₃.w) A ∧
    AgreementTests M X δ C τ j L ρ i ∧
    ∃ z D S, PairRanks M δ i X N L ρ z D S ∧
      ∃ d' u' R' μ' V' h, LiftedWord p₀ I₀ E₀ Γ Catalog Table d' u' R' μ' V' N h i r₁ (M.app g H) ∧
        AnswerAt p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i N h (M.app g H) z D S

def PlayMove (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  (r₁.k = M.empty → ∃ β C B, PadView M δ X i β C B (M.app f (M.app W δ)) ∧
    AnswerAt p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i X f M.empty β C B) ∧
  (r₁.k ≠ M.empty → ReadMove p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i)

variable {root : M.obj}
theorem play_move (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D S Γ Tree)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (stable : Stable a₁) (rank : AllRanks e₁ J E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (linked : Attached e₁) (pref : Preferred p₀ I₀ E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ))
    (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (log : FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁.n i) (nz : r₁.n ≠ M.empty)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (sel : Selection p₀ f X h₀ r₁ i) :
    PlayMove p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i := by
  have empty : M.mem (Policies.blank M) Tree :=
    delay.read.mpr ⟨M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
      Calculus.empty_map M _,fun j _ je => (M.laws.empty_spec j je).elim⟩
  constructor
  · intro zero
    obtain ⟨β,C,B,view⟩ := now.valid.view wood
    have pair : PairRanks M δ i X X X δ β C B :=
      ⟨view.ib,view.bd,view.bd,view.ina,view.ina,view.cx,view.cx,view.cx,view.wc,view.wc,
        view.bx,view.bx,view.bx,view.wb,view.wb⟩
    exact ⟨β,C,B,view,answer_at names wood sv agree present tree empty rt stable rank gap linked
      pref cf dt ht now log nz (blank_word now data empty zero) pair⟩
  intro pos
  obtain ⟨r,τ,b,P,β,C,B,H,entry,src,cut,high,ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,
    encl,hit,arrow,land,uj,ug,col,tests,z,D',S',ranks,d',u',R',μ',V',h,word⟩ :=
    selected_word delay stable ht now log sel pos
  have ok := answer_at names wood sv agree present tree empty rt stable rank gap linked
    pref cf dt ht now log nz word ranks
  exact ⟨r,τ,b,P,β,C,B,H,entry,src,cut,high,ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,
    encl,hit,arrow,land,uj,ug,col,tests,z,D',S',ranks,d',u',R',μ',V',h,word,ok⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

