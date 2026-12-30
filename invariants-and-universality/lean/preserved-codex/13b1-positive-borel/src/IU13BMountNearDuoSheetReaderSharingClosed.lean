import IU13BMountNearDuoSheetReaderClosedMap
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
def SharingClosed (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A P : M.obj)
    (r₂ : Loom.GStarRound M) (i τ w z b : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem R (M.app F z) ∧
    M.mem r₂.u L ∧ M.mem r₂.u (M.app j R) ∧ Derived.Bridge M z F Y j τ ρ L l t ∧
    Column M (M.app W τ) b (M.app a₁.enc M.empty) (key a₁ r₂.k) (M.app e₁.payload w) R ∧
    Encloses M P M.omega ρ L ∧ HasLists M L L ∧
    (∀ H C, Records M z F τ H C → Overlap M P δ H C j L ρ i ∧ RegistersInside M P ρ j C) ∧
    ∃ Catalog, Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g) ∧
      Shared p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog P z F j

theorem sharing_closed (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (stable : Stable a₁) (dt : M.mem δ θ)
    (cf : M.Cofinality θ θ) (ht : M.mem (triple M νL) (M.succ θ))
    (delay : Current.Delay M D S Γ Tree) (lw : M.mem r₁.k M.omega) (am : M.Map A r₁.k Γ)
    (ans : OddComparison e₁ νH r₁.k A r₁.s r₁.t r₁.u d x τ w g h)
    (high : AcrossCovers a₁ (M.succ (M.succ r₁.k)) b (Face.oneDown Branch.query))
    (ad : M.mem α δ)
    (env : Envelope a₁ α ρ d T j f U μ V P' f')
    (m₀ : AtCut e₁ d r₁.u R (M.app V μ) P' f')
    (now : ImageTurn p₀ I₀ E₀ f' y r₂) (book : Booked e₁ f' r₂ i)
    (zd : M.mem z δ) (path : ClosedMap e₁ P' r₂.k τ w r₂.u i z b) :
    SharingClosed p₀ I₀ E₀ Γ A P' r₂ i τ w z b := by
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  have under : Under a₁ τ := by
    intro k p hit
    obtain ⟨kd,pd⟩ := reg.mark_rank (a₁ := a₁) hit
    have mono := a₁.stages.mono a₁.inc.1.1 (below_top ans.small) ans.jump
    exact ⟨mono _ kd,mono _ pd⟩
  obtain ⟨_,kw,tm,_,_,_,_,sm,_⟩ := now.legal
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have bit : (shiftedAtoms e₁ f').X = M.two := by
    change M.app f' e₁.atoms.X = _
    rw [e₁.bx]
    exact (m₀.nat tw).2
  rw [bit] at sm
  obtain ⟨F,r,L,Y,j',l',t',R',lev,zr,rd,lp,yp,jp,rx,ul,hit,br,col,encl,closed,shares⟩ := path
  rw [←a₁.stages.agree lev a₁.inc.1.1 (below_top zd) (below_top br.small)] at col
  obtain ⟨m,mark,mb⟩ := (e₁.auth _ _ _).mp book.node
  have kt := fixed_key stable ans.small ans.inc kw
  have law := base_law (e := e₁) delay lw am ans.lowerMap ans.lowerTuple ht kw sm tm mark
    ans.small ans.inc kt ans.lowerTruth high col
  obtain ⟨Catalog,cat⟩ := a₁.move_graph ht (below_top (below_top a₁.high))
  exact ⟨F,r,L,Y,j',l',t',R',lev,zr,rd,lp,yp,jp,rx,ul,hit,br,col,encl,closed,shares,Catalog,cat,
    shared p₀ I₀ E₀ names wood sv agree present tree empty kw sm tm book under ans.root
      mark mb law dt br zd rd rx ul hit (fun _ _ h => (shares _ _ h).1) cat⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
