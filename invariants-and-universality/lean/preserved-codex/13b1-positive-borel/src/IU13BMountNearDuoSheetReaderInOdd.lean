import IU13BMountNearDuoSheetReaderExpand
import IU13BMountNearDuoSheetReaderShiftNode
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

def InOdd (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A τ w R : M.obj)
    (r₂ : Loom.GStarRound M) (i L ρ l t : M.obj) :=
  ∀ U, ∃ μ V P f, Expanded p₀ I₀ E₀ Γ A τ w R r₂.u L ρ l t U μ V P f ∧
    Entered e₁ f i (M.succ r₂.k) r₂.u ∧
    (shiftedAtoms e₁ f).node r₂.u r₂.s r₂.t ∧
    ShiftNode e₁ f Γ r₂.k r₂.s r₂.t A r₂.u

theorem in_odd (p₀ : Policy e₁ Clock νH) (I₀ E₀ : M.obj) (dt : M.mem δ θ)
    (br : Derived.Bridge M z F Y j τ ρ L l t) (zd : M.mem z δ) (rd : M.mem ρ δ)
    (rx : M.mem R (M.app F z)) (ul : M.mem r₂.u L) (hit : M.mem r₂.u (M.app j R))
    (kw : M.mem r₂.k M.omega) (book : Booked e₁ f' r₂ i) (under : Under a₁ τ)
    (mark : M.atPair a₁.marks (M.ordered r₂.s r₂.t) m)
    (mb : M.mem m (M.app e₁.payload r₂.u))
    (law : Law M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree Γ νL r₂.k r₂.s r₂.t A R
      e₁.atoms.types m) : InOdd p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t := by
  intro U
  obtain ⟨μ,V,P,f,ext⟩ := expand p₀ I₀ E₀ Γ A w dt br zd rd rx ul hit U
  refine ⟨μ,V,P,f,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,path,stock,gx,ax,_,move⟩ := ext
  have ent := path.retain book.below (M.laws.infinity.1.2 _ kw) book.original ul book.key
  exact ⟨ent,path.step.node under stock.data.d11 stock.power ent book.node,
    shift path.step stock under kw gx ax mark law move ent mb⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
