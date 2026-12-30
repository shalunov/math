import IU13BMountNearDuoFront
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

def Tagged (N : ZFCModel.{0}) (z₀ z₁ K d c B : N.obj) :=
  N.mem (N.ordered c (tab N z₀ z₁ K d)) B

theorem tagged_code (z₀ z₁ K d c B : Nat) :
    Scope.codesIn (fun N _ r => Tagged N (r z₀) (r z₁) (r K) (r d) (r c) (r B)) := by
  refine Scope.ciChange (Scope.ciBex B (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 3 (c+4) 2)
    (Scope.ciAnd (Scope.ciPair 2 1 0)
    (Scope.ciAnd (Scope.ciOrdered 1 (z₀+4) (K+4))
    (Scope.ciOrdered 0 (z₁+4) (d+4))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨p,pb,t,_,l,_,s,_,e,f,g,h⟩
    change p = N.ordered (r c) t at e
    change t = N.pair l s at f
    change l = N.ordered (r z₀) (r K) at g
    change s = N.ordered (r z₁) (r d) at h
    rw [e,f,g,h] at pb
    exact pb
  intro h
  have tp := (ordered_parts tr (tr _ (mem B) _ h)).2
  exact ⟨_,h,_,tp,_,tr _ tp _ ((N.laws.pair_spec _ _ _).mpr (.inl rfl)),
    _,tr _ tp _ ((N.laws.pair_spec _ _ _).mpr (.inr rfl)),rfl,rfl,rfl,rfl⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
