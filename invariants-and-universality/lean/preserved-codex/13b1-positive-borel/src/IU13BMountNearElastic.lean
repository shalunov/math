import IU13BMountNearRecord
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

def ElasticRead (N : ZFCModel.{0}) (Pay Ar Max In Inc Stretch w : N.obj) :=
  Rule5ElasticToken N Pay Ar Max In Inc Stretch w

theorem elasticRead_code (Pay Ar Max In Inc Stretch w : Nat) :
    Scope.codesIn (fun N _ r => ElasticRead N (r Pay) (r Ar) (r Max) (r In) (r Inc) (r Stretch) (r w)) := by
  refine Scope.ciChange (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+6) (w+6) 5)
    (Scope.ciAnd (Scope.ciEntry (Ar+6) (w+6) 4)
    (Scope.ciAnd (Scope.ciEntry (Max+6) 4 3)
    (Scope.ciAnd (Scope.ciMem 3 5)
    (Scope.ciAnd (Scope.ciEntry (In+6) 4 2)
    (Scope.ciAnd (Scope.ciMem 2 5)
    (Scope.ciAnd (Scope.ciEntry (Inc+6) 4 1)
    (Scope.ciAnd (Scope.ciMem 1 5)
    (Scope.ciAnd (Scope.ciEntry (Stretch+6) 4 0)
    (Scope.ciMem 0 5)))))))))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨t,_,a,_,p,_,b,_,i,_,s,_,rest⟩
    exact ⟨t,a,p,b,i,s,rest⟩
  rintro ⟨t,a,p,b,i,s,h,ar,mp,pt,ib,bt,ii,it,ss,st⟩
  have tu := (ordered_parts tr (tr _ (mem Pay) _ h)).2
  exact ⟨t,tu,a,(ordered_parts tr (tr _ (mem Ar) _ ar)).2,p,tr _ tu _ pt,b,tr _ tu _ bt,
    i,tr _ tu _ it,s,tr _ tu _ st,h,ar,mp,pt,ib,bt,ii,it,ss,st⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
