import IU13BMountNearDuoSheetReaderUnseal
import IU13BMountNearDuoSheetReaderSelectedWord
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
def Joined (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f Catalog Table Γ νH k s t A u d x : M.obj) :=
  ∃ X, M.Map X k (M.app f Γ) ∧ M.sub A X ∧
    M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH) ∧
    LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Tree) k X (M.app f νH)
      (M.succ (M.app f νH)) x d (M.app e₁.payload x) (M.succ k) ∧
    ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog k s t X d x y ξ w


variable {root mark : M.obj}

theorem paired_labels (names : ExactNames e₁) (wood : Woodin M δ) (seven : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (kw : M.mem k M.omega) (dd : M.mem d δ)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (path : Returns e₁ τ v R Z P f L) (stock : Supplies p₀ I₀ E₀ Z)
    (gx : M.mem Γ Z) (hx : M.mem νH Z)
    (law : Branch.OnImage e₁ f Catalog Γ νH k s t root mark)
    (charged : Charged e₁ f Table Γ νH k s t c)
    (keyed : Hit e₁ k u d c)
    (ue : Entered e₁ f d (M.succ k) u)
    (reach : Branch.Continues M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) (M.app f Γ) (M.app f νL) k s t A u) :
    ∃ x, Shorter e₁ k u d x ∧ Entered e₁ f d k x ∧ Joined e₁ f Catalog Table Γ νH k s t A u d x := by
  have step := path.step
  have row := stock.data
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top step.below) _ step.strong.2.1
  have mirror := lift_mirrors step.arrow step.source step.target row.d0 row.d2 stock.rz stock.sz
    stock.lz step.pay stock.tree gx stock.low hx (step.nat kw).1
    (ground_mirrors (e := e₁) agree present kw)
  rw [(step.nat M.laws.infinity.1.1).2,step.fixed _ om,(step.nat kw).2] at mirror
  obtain ⟨X,_,_,xm,sub,rfl,rfl,hit,lo⟩ := reach
  have hi := mirror _ _ hit xm u lo
  have empty : M.sub (M.app f M.empty) X := by
    rw [(step.nat M.laws.infinity.1.1).2]
    exact fun _ h => (M.laws.empty_spec _ h).elim
  have tw : Twin e₁ f Γ νH k s t M.empty u := ⟨X,xm,empty,hit,lo,hi⟩
  obtain ⟨x,cut,xe⟩ := path.trim names stock wood hx kw dd ue tw
  have df : M.mem d (M.app f δ) := by rwa [path.still]
  have entry := charged X hit xm u ue.1 d df x xe.1
    ⟨ue.2.1,xe.2.1,ue.2.2.1,xe.2.2.1,hi,_,_,ue.2.2.2,xe.2.2.2,cut.2.2.2.2⟩
    _ xe.2.2.2 (keyed _ cut)
  refine ⟨x,cut,xe,X,xm,sub,hit,lo,hi,entry,?_⟩
  intro y yd
  have ans := law X hit xm _ ue.1 _ df _ xe.1
    ⟨ue.2.1,xe.2.1,ue.2.2.1,xe.2.2.1,hi,_,_,ue.2.2.2,xe.2.2.2,cut.2.2.2.2⟩ y (by rwa [path.still])
  exact path.unseal stock rt mt seven kw ans
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

