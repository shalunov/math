import IU13BMountNearDuoSheetReaderRelativeAbove
import IU13BMountNearDuoSheetReaderSharingClosed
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
def RelativeChoice (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A P : M.obj)
    (r₂ : Loom.GStarRound M) (i τ w z b : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem R (M.app F z) ∧
    M.mem r₂.u L ∧ M.mem r₂.u (M.app j R) ∧ Derived.Bridge M z F Y j τ ρ L l t ∧
    Column M (M.app W τ) b (M.app a₁.enc M.empty) (key a₁ r₂.k) (M.app e₁.payload w) R ∧
    Encloses M P M.omega ρ L ∧ HasLists M L L ∧
    (∀ H C, Records M z F τ H C → Overlap M P δ H C j L ρ i ∧ RegistersInside M P ρ j C) ∧
    ∃ Catalog, Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g) ∧
      ∃ Table, Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table
        (fun d q g => MovesAt a₁ νH d q g) ∧
        ∃ p, AcrossRanks a₁ (M.succ r₂.k) p Witness.query ∧
          RelativeAbove p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog Table P z F j p

theorem relative_choice (names : ExactNames e₁) (wood : Woodin M δ) (linked : Attached e₁)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem r₂.k M.omega)
    (book : Booked e₁ f' r₂ i) (under : Under a₁ τ) (zd : M.mem z δ)
    (pr : ProgramAt a₁ (M.succ r₂.k) c Require) (keyed : Hit e₁ r₂.k r₂.u i c)
    (init : SharingClosed p₀ I₀ E₀ Γ A P r₂ i τ w z b) :
    RelativeChoice p₀ I₀ E₀ Γ A P r₂ i τ w z b := by
  obtain ⟨F,ρ,L,Y,j,l,t,R,lev,zr,rd,lp,yp,jp,rx,ul,memb,br,col,encl,closed,shares,Catalog,cat,supply⟩ := init
  obtain ⟨p,full⟩ := Witness.compile a₁ (M.laws.infinity.1.2 _ kw)
  obtain ⟨Table,tbl⟩ := a₁.move_graph p₀.guard.bound p₀.guard.above
  exact ⟨F,ρ,L,Y,j,l,t,R,lev,zr,rd,lp,yp,jp,rx,ul,memb,br,col,encl,closed,shares,Catalog,cat,
    Table,tbl,p,full,relative_above names wood stable cf dt gap kw tree book under pr keyed full tbl
      linked br zd rd closed shares supply⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
