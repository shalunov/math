import IU13BMountNearDuoSheetReaderRule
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
theorem Rule.target {b₀ : Loom.GStarAtoms M} {pay marks : M.obj}
    (auth : ∀ u s t, b₀.node u s t ↔ NativeGstar.ActualPayloadNode M pay marks u s t)
    (bit : b₀.X = M.two)
    (rule : Rule M U M.empty M.omega M.two b₀.types b₀.arity b₀.domain b₀.elastic
      b₀.root b₀.exceeds pay marks r₁.n r₁.l r₁.k r₁.t r₁.u r₁.s V L W' T X) :
    M.mem r₁.l M.omega ∧ Loom.GStarII b₀ r₁ M.two V L W' T X := by
  obtain ⟨nw,lw,kw,tm,ut,⟨i,_,j,_,rfl,rfl,arity⟩,elastic,xm,sm,front,
    ⟨a,_,c,_,D,_,rfl,mark,paid,dc⟩,⟨d,_,dom,h⟩,alt⟩ := rule
  rw [←bit] at xm sm
  refine ⟨lw,nw,kw,tm,ut,arity,elastic,xm,sm,?_,(auth _ _ _).mpr ⟨c,mark,?_⟩,⟨d,dom,?_⟩,?_⟩
  · intro i ik
    obtain ⟨ix,b,_,sb,xb⟩ := front i ik
    exact ⟨ix,(map_at sm sb).trans (map_at xm xb).symm⟩
  · rwa [paid.read]
  · rcases h with h | ⟨nz,b,bd,p⟩
    · exact .inl h
    exact .inr ⟨nz,b,p,bd⟩
  rcases alt with h|⟨nz,ln,j,jw,v,_,b,_,lj,lv,lb,succ,vm,sub,exc⟩
  · exact .inl h
  refine .inr ⟨nz,ln,j,v,b,lj,lv,lb,⟨jw,succ,vm,?_⟩,exc⟩
  intro i ij
  obtain ⟨e,_,ve,te⟩ := sub _ ij
  exact (map_at vm ve).trans (map_at tm te).symm
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
