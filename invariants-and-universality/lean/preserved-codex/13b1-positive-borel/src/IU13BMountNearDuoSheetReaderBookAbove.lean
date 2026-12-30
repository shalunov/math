import IU13BMountNearDuoSheetReaderBookRows
import IU13BMountNearDuoSheetReaderOddStock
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
def BookAbove (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A τ w R : M.obj)
    (r₂ : Loom.GStarRound M) (i L ρ l t Catalog Table X z F j p : M.obj) :=
  ∀ U, ∃ μ V P f,
    Expanded p₀ I₀ E₀ Γ A τ w R r₂.u L ρ l t (provisions e₁ Catalog
      (M.ordered νH (M.ordered (triple M νL) (extra M νH Table U)))) μ V P f ∧
    M.mem U (M.app V μ) ∧ Returns e₁ τ w R (M.app V μ) P f L ∧
    Reads M z F j L f ∧ Common M δ i X P ∧
    Entered e₁ f i (M.succ r₂.k) r₂.u ∧
    (shiftedAtoms e₁ f).node r₂.u r₂.s r₂.t ∧
    ∃ x, Shorter e₁ r₂.k r₂.u i x ∧ Entered e₁ f i r₂.k x ∧
      BookRows e₁ X P f Catalog Table Γ νH r₂.k r₂.s r₂.t A r₂.u i x p L ρ


theorem book_above (dt : M.mem δ θ) (hx : Local M X) (ls : HasLists M X X)
    (lx : M.mem L X) (rd : M.mem ρ δ) (dr : M.mem τ ρ) (reg : M.sub ρ L)
    (closed : HasLists M L L) (td : M.mem τ i)
    (init : TablesAbove p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog Table X z F j p) :
    BookAbove p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog Table X z F j p := by
  intro U
  obtain ⟨μ,V,P,f,ext,um,path,read,comm,entry,node,x,cut,xe,rows⟩ := init U
  have tp := (odd_stock dt ext rd dr reg closed).stock.toFiniteCore
  have orig := ext
  obtain ⟨_,_,_,_,_,_,_,cf,lev,tm,_⟩ := orig
  have law := image_shelter a₁.inc a₁.stages cf.1.1 lev (cf.1.1.1 _ tm _ dt)
    path.step.arrow tp.trans path.still
  exact ⟨μ,V,P,f,ext,um,path,read,comm,entry,node,x,cut,xe,book_rows tp law hx ls lx reg td path rows⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
