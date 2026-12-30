import IU13BMountNearSlotCode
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

def Live (N : ZFCModel.{0}) (Z Ω R Sat L Pay T k X u ν : N.obj) :=
  ∃ η H S C B g, η = N.succ ν ∧ N.atPair R η H ∧ N.atPair Sat η S ∧ N.atPair L u C ∧
    N.atPair Pay u B ∧ N.Map g Ω H ∧ Slots N Z T X k ν g ∧
    Loom.typeTruth N C S g B ∧ ∃ c, N.mem c B

theorem live_code (Z Ω R Sat L Pay T k X u ν : Nat) :
    Scope.codesIn (fun N _ r => Live N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r T) (r k)
      (r X) (r u) (r ν)) := by
  refine Scope.ciChange (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (next_code (ν+6) 5)
      (Scope.ciAnd (Scope.ciEntry (R+6) 5 4)
      (Scope.ciAnd (Scope.ciEntry (Sat+6) 5 3)
      (Scope.ciAnd (Scope.ciEntry (L+6) (u+6) 2)
      (Scope.ciAnd (Scope.ciEntry (Pay+6) (u+6) 1)
      (Scope.ciAnd (Scope.ciMap 0 (Ω+6) 4)
      (Scope.ciAnd (slots_code (Z+6) (T+6) (X+6) (k+6) (ν+6) 0)
      (Scope.ciAnd (truth_code 2 3 0 1)
      (Scope.ciSome (Scope.ciMem 0 2)))))))))))))))) ?_
  intro N U tr r m
  constructor
  · rintro ⟨η,_,H,_,S,_,C,_,B,_,g,_,eq,rh,ss,lc,pb,gm,sl,truth,c,_,cb⟩
    exact ⟨η,H,S,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth,c,cb⟩
  rintro ⟨η,H,S,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth,c,cb⟩
  obtain ⟨e,h⟩ := ordered_parts tr (tr _ (m R) _ rh)
  have s := (ordered_parts tr (tr _ (m Sat) _ ss)).2
  have b := (ordered_parts tr (tr _ (m Pay) _ pb)).2
  have y := (ordered_parts tr (tr _ s _ ((truth _).mp cb).2)).2
  exact ⟨η,e,H,h,S,s,C,(ordered_parts tr (tr _ (m L) _ lc)).2,B,b,g,y,
    eq,rh,ss,lc,pb,gm,sl,truth,c,tr _ b _ cb,cb⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
