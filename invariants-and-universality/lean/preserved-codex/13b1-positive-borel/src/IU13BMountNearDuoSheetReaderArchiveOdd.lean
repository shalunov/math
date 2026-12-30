import IU13BMountNearDuoSheetReaderActualOdd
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
theorem AtSource.stock (src : AtSource p₀ Γ Catalog P n k s t w ξ) :
    RegStock M P δ := by
  obtain ⟨_,μ,V,room,orig⟩ := src
  have reg := ground_regStock a₁.inc a₁.stages room.cm.1.1 room.lev room.dm
  rcases orig with ⟨_,eq,_⟩ | ⟨_,f,d,u,R,L,_,_,_,_,path,_⟩
  · rwa [eq]
  have m := path.step
  have lift := (transport_local (regStock_code 0) m.arrow m.source m.target 0
    (fun _ => δ) path.dx (fun _ _ => path.dx)).mp reg
  rwa [path.still] at lift

def ChosenOdd (p₀ : Policy e₁ Clock νH) (Γ Catalog X f h₀ : M.obj) (r₁ : Loom.GStarRound M) (i : M.obj) :=
  r₁.k ≠ M.empty → ∃ r : Loom.GStarRound M, ∃ τ b P β C B,
    SelectedEntry p₀ f X h₀ r₁ r i τ ∧ AtSource p₀ Γ Catalog P r₁.l r.k r.s r.t r.w τ ∧
    CommonCut M δ i P X τ β C B ∧
    AcrossCovers a₁ (M.succ (M.succ r.k)) b (Face.oneDown Branch.query) ∧
    OddMove e₁ f X P τ β C B i b r₁ r

theorem archive_odd
    (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (past : Archived p₀ Γ Catalog X f h₀ r₁.n i)
    (sel : Selection p₀ f X h₀ r₁ i) :
    ChosenOdd p₀ Γ Catalog X f h₀ r₁ i := by
  intro nz
  obtain ⟨r,τ,b,entry,high,law,_⟩ := sel nz
  obtain ⟨r',slot,ξ,P,β,C,B,mark,src,cut⟩ := past _ entry.prior
  have eq := unique_slot now.valid.toSitting slot.saved entry.atIndex.saved
  subst r'
  have de := (map_at e₁.dm mark.dom).symm.trans (map_at e₁.dm entry.marked.dom)
  subst ξ
  obtain ⟨α,F,room,_⟩ := src.2
  exact ⟨r,τ,b,P,β,C,B,entry,src,cut,high,actual_odd now room src.stock cut src.1 law⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

