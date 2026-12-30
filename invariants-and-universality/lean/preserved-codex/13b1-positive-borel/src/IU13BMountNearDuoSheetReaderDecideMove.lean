import IU13BMountNearDuoSheetReaderIssuedStep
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
theorem PlayPlan.decide
    (plan : PlayPlan p₀ I₀ E₀ Γ Catalog Table)
    (live : InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i)
    (zd : M.mem z δ) :
    ∃ N g h v ξ, IssuedStep p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i z N g h v ξ ∧
      M.mem z ξ ∧ M.mem i ξ ∧ M.mem ξ δ ∧
      Passage p₀ I₀ E₀ d u R (M.app V μ) X N f h g h₀ r₁ i ∧
      BothReplies p₀ h g r₁ i v ξ ∧
      ∀ flag want, Pick M Clock r₁.n flag want →
      ∃ x y, ∃ r₂ : Loom.GStarRound M, ∃ k₀,
        Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀ ∧
        Retains p₀ f h g h₀ y r₁.n i ∧
        InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V N h y r₂ k₀ := by
  obtain ⟨P,F,U,β,C,B,source,p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,go⟩ :=
    source_word (plan.play _ _ _ _ _ _ _ _ _ _ live)
  obtain ⟨y,ξ,v,zy,ans,mark,src,ρ,L,Y,j,l,t,A,N,g,h,rd,br,xr,lp,yp,jp,lc,tc,ac,vl,encl,arrow,
    di,land,vj,vg,link,way,path,newroom,low,ok,tests,act,next⟩ := go _ zd
  refine ⟨N,g,h,v,ξ,⟨P,F,U,β,C,B,source,p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,y,zy,ans,
    mark,src,ρ,L,Y,j,l,t,A,rd,br,xr,lp,yp,jp,lc,tc,ac,vl,encl,arrow,di,land,vj,vg,link,way,path,
    newroom,low,ok,tests⟩,(ord_mem a₁.inc.1.1 ans.small).1 _ ans.above _ zy,ans.past,ans.small,
    way,ok,?_⟩
  intro flag want pick
  obtain ⟨b,y',r₂,k₀,move⟩ := act _ _ pick
  obtain ⟨kept,next,log⟩ := next _ _ _ _ _ _ move
  have nz : r₂.n ≠ M.empty := by
    have lt : M.mem r₁.n r₂.n := by
      rw [move.date]
      exact (M.mem_succ _ _).mpr (.inr rfl)
    intro eq
    rw [eq] at lt
    exact M.laws.empty_spec _ lt
  exact ⟨b,y',r₂,k₀,move,kept,live.data,next,log,nz⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

