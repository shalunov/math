import IU13BMountNearDuoSheetReaderRankBook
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
def RankRelation (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ q y : M.obj) :=
  ∃ X f h i models labels charts, ∃ r : Loom.GStarRound M,
    q = probe M X f h i models labels charts r ∧
    RankBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts r y

theorem rank_relation (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (q y : Nat) :
    CodeWith M (fun r => RankRelation p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (r q) (r y)) := by
  have test : CodeWith M (fun v => ∃ X f h i models labels charts n l k t u w a s,
      v q = probe M X f h i models labels charts ⟨n,l,k,t,u,w,a,s⟩ ∧
      RankBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts ⟨n,l,k,t,u,w,a,s⟩ (v y)) := by
    iterate 15 apply CodeWith.some
    apply CodeWith.both
    · simp only [probe,Loom.packet]
      playcode ok
    apply code_rank_book ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀
  apply test.congr
  intro v
  constructor
  · rintro ⟨X,f,h,i,m,l,c,n,j,k,t,u,w,a,s,hq,o⟩
    exact ⟨X,f,h,i,m,l,c,⟨n,j,k,t,u,w,a,s⟩,hq,o⟩
  rintro ⟨X,f,h,i,m,l,c,r,hq,o⟩
  exact ⟨X,f,h,i,m,l,c,r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,hq,o⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


