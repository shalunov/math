import IU13BMountNearDuoSheetReaderBasedFile
import IU13BMountNearDuoSheetReaderBasedTape
import IU13BMountNearDuoSheetReaderCodeTurn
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}

theorem BasedTape.file
    (tape : BasedTape p₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ n i models labels)
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (ht : M.mem (triple M νL) (M.succ θ)) :
    FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ n i := by
  intro j jn
  obtain ⟨r,slot,P,H,τ,β,C,B,_,_,base,_,_,_,_,cut⟩ := tape j jn
  obtain ⟨stamp,src⟩ := base.file seed stable tree ht slot.arity
  exact ⟨r,slot,τ,P,β,C,B,H,stamp,src,cut⟩

def BasedPlay (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i models labels : M.obj) :=
  MovingStage M δ W d Z X f ∧ ImageTurn p₀ I₀ E₀ f h₀ r₁ ∧
  M.mem d i ∧ M.mem i δ ∧ M.atPair (M.app f e₁.atoms.domain) r₁.u i ∧
  BasedTape p₀ Γ Catalog d Z τ₀ w₀ X f h₀ r₁.n i models labels ∧ r₁.n ≠ M.empty

theorem BasedPlay.live
    (cur : BasedPlay p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels)
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (names : ExactNames e₁) (sv : RuleSeven e₁) (rank : AllRanks e₁ L E₀)
    (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (ht : M.mem (triple M νL) (M.succ θ)) :
    InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i := by
  obtain ⟨_,_,stage,room⟩ := seed.anchor
  obtain ⟨a,b,c,d,e,t,nz⟩ := cur
  exact (reduced_turn_iff names sv rank stage room seed.data).mp
    ⟨a,b,c,d,e,t.file seed stable tree ht,nz⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

