import IU13BMountNearRows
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

def LowerRecord (N : ZFCModel.{0}) (Z Ω R S L Pay Catalog T k X ν η w τ b q : N.obj) :=
  ∃ H Sat C g a, N.atPair R η H ∧ N.atPair S η Sat ∧ N.atPair L w C ∧
    N.atPair Pay w b ∧ N.Map g Ω H ∧ Slots N Z T X k ν g ∧ Loom.typeTruth N C Sat g b ∧
    a = N.ordered τ q ∧ N.atPair Catalog a g

theorem lowerRecord_code (Z Ω R S L Pay Catalog T k X ν η w τ b q : Nat) :
    Scope.codesIn (fun N _ r => LowerRecord N (r Z) (r Ω) (r R) (r S) (r L) (r Pay) (r Catalog) (r T) (r k) (r X) (r ν) (r η) (r w) (r τ) (r b) (r q)) := by
  refine Scope.ciChange (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (R+5) (η+5) 4)
    (Scope.ciAnd (Scope.ciEntry (S+5) (η+5) 3)
    (Scope.ciAnd (Scope.ciEntry (L+5) (w+5) 2)
    (Scope.ciAnd (Scope.ciEntry (Pay+5) (w+5) (b+5))
    (Scope.ciAnd (Scope.ciMap 1 (Ω+5) 4)
    (Scope.ciAnd (slots_code (Z+5) (T+5) (X+5) (k+5) (ν+5) 1)
    (Scope.ciAnd (truth_code 2 3 1 (b+5))
    (Scope.ciAnd (Scope.ciOrdered 0 (τ+5) (q+5))
    (Scope.ciEntry (Catalog+5) 0 1)))))))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨H,_,S,_,C,_,g,_,a,_,rest⟩
    exact ⟨H,S,C,g,a,rest⟩
  rintro ⟨H,Sat,C,g,a,rh,ss,lc,bp,gm,tu,gt,eq,ag⟩
  obtain ⟨au,gu⟩ := ordered_parts tr (tr _ (mem Catalog) _ ag)
  exact ⟨H,(ordered_parts tr (tr _ (mem R) _ rh)).2,
    Sat,(ordered_parts tr (tr _ (mem S) _ ss)).2,C,(ordered_parts tr (tr _ (mem L) _ lc)).2,
    g,gu,a,au,rh,ss,lc,bp,gm,tu,gt,eq,ag⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
