import IU13BMountNearDuoSheetReaderPlaySeed
import IU13BMountNearDuoSheetReaderBasedSource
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

theorem BasedSource.file
    (fromTape : BasedSource e₁ Γ Catalog d (M.app V μ) τ₀ w₀ P j k s t w τ H)
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (ht : M.mem (triple M νL) (M.succ θ)) (kw : M.mem k M.omega) :
    MarkedReply e₁ k w τ ∧ IssuedFrom p₀ I₀ E₀ Γ Catalog Table P j k s t w τ H := by
  rcases fromTape with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨nz,F,i,x,y,m,dt,vm,node,ans⟩
  · exact ⟨seed.stamp,seed.issued⟩
  obtain ⟨_,_,start,room⟩ := seed.anchor
  obtain ⟨old,work⟩ := (moving_stage_iff start room).mp m
  exact ⟨imprinted stable tree kw ht old seed.data vm node ans,
    μ,V,work,seed.data,.inr ⟨nz,F,d,u,R,i,x,y,old,dt,vm,node,ans⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

