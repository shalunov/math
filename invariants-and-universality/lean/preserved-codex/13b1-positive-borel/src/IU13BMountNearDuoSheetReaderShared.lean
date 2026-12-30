import IU13BMountNearDuoSheetReaderCommonHeight
import IU13BMountNearDuoSheetReaderJointMap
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
def Shared (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A τ w R : M.obj)
    (r₂ : Loom.GStarRound M) (i L ρ l t Catalog X z F j : M.obj) :=
  ∀ U, ∃ μ V P f,
    Expanded p₀ I₀ E₀ Γ A τ w R r₂.u L ρ l t (provisions e₁ Catalog
      (M.ordered νH (M.ordered (triple M νL) U))) μ V P f ∧
    M.mem U (M.app V μ) ∧ Returns e₁ τ w R (M.app V μ) P f L ∧
    Reads M z F j L f ∧ Common M δ i X P ∧
    Entered e₁ f i (M.succ r₂.k) r₂.u ∧
    (shiftedAtoms e₁ f).node r₂.u r₂.s r₂.t ∧
    ∃ x, Shorter e₁ r₂.k r₂.u i x ∧ Entered e₁ f i r₂.k x ∧
      Back e₁ f Catalog Γ νH r₂.k r₂.s r₂.t A r₂.u i x

theorem shared (p₀ : Policy e₁ Clock νH) (I₀ E₀ : M.obj)
    (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem r₂.k M.omega) (sm : M.Map r₂.s r₂.k M.two) (tm : M.Map r₂.t r₂.k M.omega)
    (book : Booked e₁ f' r₂ i) (under : Under a₁ τ) (rt₀ : e₁.atoms.node w M.empty M.empty)
    (mark : M.atPair a₁.marks (M.ordered r₂.s r₂.t) m)
    (mb : M.mem m (M.app e₁.payload r₂.u))
    (law : Law M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree Γ νL r₂.k r₂.s r₂.t A R
      e₁.atoms.types m)
    (dt : M.mem δ θ) (br : Derived.Bridge M z F Y j τ ρ L l t)
    (zd : M.mem z δ) (rd : M.mem ρ δ)
    (rx : M.mem R (M.app F z)) (ul : M.mem r₂.u L) (hit : M.mem r₂.u (M.app j R))
    (shares : ∀ H C, Records M z F τ H C → Overlap M X δ H C j L ρ i)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g)) :
    Shared p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog X z F j := by
  obtain ⟨root,rt,_⟩ := (e₁.auth _ _ _).mp rt₀
  have om := (ord_mem a₁.inc.1.1 rd).1 _ br.above _ br.crit.2.1
  intro U
  obtain ⟨μ,V,P,f,ext,test,common⟩ := common_height p₀ I₀ E₀ Γ A w dt br zd rd rx ul hit shares
    (provisions e₁ Catalog (M.ordered νH (M.ordered (triple M νL) U)))
  have path := reverse_cut om ext
  refine ⟨μ,V,P,f,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prov,_,_,_,_,stock,gx,ax,_,move⟩ := ext
  have ent := path.toAlong.retain book.below (M.laws.infinity.1.2 _ kw) book.original ul book.key
  have node := path.step.node under stock.data.d11 stock.power ent book.node
  have reach := shift path.step stock under kw gx ax mark law move ent mb
  obtain ⟨keep,hx,perm⟩ := permits_in_odd path.step stock gx under prov wood sv p₀.guard.gap
    p₀.guard.bound tree empty kw sm tm rt mark cat
  have twins := repeat_at_high path.step stock gx hx agree present kw book.node ent reach
  obtain ⟨x,short,xe⟩ := path.trim names stock wood hx kw book.below ent twins
  have dd : M.mem i (M.app f δ) := by rw [path.still]; exact book.below
  have cofinal := Branch.OnImage.answers perm twins ent xe dd short
  exact ⟨keep,path,test,common,ent,node,x,short,xe,path.back stock cofinal rt mark sv kw⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
