import IU13BMountNearElastic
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

def Grant (N : ZFCModel.{0}) (Z Ω R Sat L Pay Catalog T k ν η q p δ Types Dom Ar High Cap Exc Max In Inc Stretch root mark X d x z : N.obj) :=
  ∃ τ, N.mem τ δ ∧ N.mem z τ ∧ N.mem d τ ∧ ∃ w, N.mem w Types ∧
    N.atPair Dom w τ ∧ N.atPair Ar w p ∧ N.atPair High w q ∧ N.atPair Cap w q ∧ N.atPair Exc w x ∧
    ElasticRead N Pay Ar Max In Inc Stretch w ∧
    ∃ b a, N.atPair Pay w b ∧ N.mem root b ∧ N.mem mark b ∧ a = N.ordered p b ∧ w = N.ordered τ a ∧
      LowerRecord N Z Ω R Sat L Pay Catalog T k X ν η w τ b p

theorem grant_code (Z Ω R Sat L Pay Catalog T k ν η q p δ Types Dom Ar High Cap Exc Max In Inc Stretch root mark X d x z : Nat) :
    Scope.codesIn (fun N _ r => Grant N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r Catalog) (r T) (r k) (r ν) (r η) (r q) (r p) (r δ) (r Types) (r Dom) (r Ar) (r High) (r Cap) (r Exc) (r Max) (r In) (r Inc) (r Stretch) (r root) (r mark) (r X) (r d) (r x) (r z)) := by
  refine Scope.ciChange (Scope.ciBex δ (Scope.ciAnd (Scope.ciMem (z+1) 0)
    (Scope.ciAnd (Scope.ciMem (d+1) 0)
    (Scope.ciBex (Types+1) (Scope.ciAnd (Scope.ciEntry (Dom+2) 0 1)
    (Scope.ciAnd (Scope.ciEntry (Ar+2) 0 (p+2))
    (Scope.ciAnd (Scope.ciEntry (High+2) 0 (q+2))
    (Scope.ciAnd (Scope.ciEntry (Cap+2) 0 (q+2))
    (Scope.ciAnd (Scope.ciEntry (Exc+2) 0 (x+2))
    (Scope.ciAnd (elasticRead_code (Pay+2) (Ar+2) (Max+2) (In+2) (Inc+2) (Stretch+2) 0)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+4) 2 1)
    (Scope.ciAnd (Scope.ciMem (root+4) 1)
    (Scope.ciAnd (Scope.ciMem (mark+4) 1)
    (Scope.ciAnd (Scope.ciOrdered 0 (p+4) 1)
    (Scope.ciAnd (Scope.ciOrdered 2 3 0)
    (lowerRecord_code (Z+4) (Ω+4) (R+4) (Sat+4) (L+4) (Pay+4) (Catalog+4) (T+4) (k+4) (X+4) (ν+4) (η+4) 2 3 1 (p+4))))))))))))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨τ,td,zt,dt,w,wt,wd,wa,hi,ca,ex,el,b,_,a,_,rest⟩
    exact ⟨τ,td,zt,dt,w,wt,wd,wa,hi,ca,ex,el,b,a,rest⟩
  rintro ⟨τ,td,zt,dt,w,wt,wd,wa,hi,ca,ex,el,b,a,pb,rb,mb,eq,we,val⟩
  have wu := tr _ (mem Types) _ wt
  rw [we] at wu
  exact ⟨τ,td,zt,dt,w,wt,wd,wa,hi,ca,ex,el,b,(ordered_parts tr (tr _ (mem Pay) _ pb)).2,
    a,(ordered_parts tr wu).2,pb,rb,mb,eq,we,val⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
