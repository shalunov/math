import IU13BMountNearGrant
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

def Accepts (N : ZFCModel.{0}) (Z Ω R Sat L Pay T k β q p Dom Ar F X d x u : N.obj) :=
  N.atPair Dom u d ∧ N.atPair Dom x d ∧ N.atPair Ar u p ∧ N.atPair Ar x q ∧
    Live N Z Ω R Sat L Pay T k X u β ∧
      ∃ B C, N.atPair Pay u B ∧ N.atPair Pay x C ∧ RawCut N Ω F q B C

theorem accepts_code (Z Ω R Sat L Pay T k β q p Dom Ar F X d x u : Nat) :
    Scope.codesIn (fun N _ r => Accepts N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r T) (r k) (r β) (r q) (r p) (r Dom) (r Ar) (r F) (r X) (r d) (r x) (r u)) := by
  refine Scope.ciChange (Scope.ciAnd (Scope.ciEntry Dom u d)
    (Scope.ciAnd (Scope.ciEntry Dom x d)
    (Scope.ciAnd (Scope.ciEntry Ar u p)
    (Scope.ciAnd (Scope.ciEntry Ar x q)
    (Scope.ciAnd (live_code Z Ω R Sat L Pay T k X u β)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+2) (u+2) 1)
    (Scope.ciAnd (Scope.ciEntry (Pay+2) (x+2) 0)
    (rawCut_code (Ω+2) (F+2) (q+2) 1 0)))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨ud,xd,ua,xa,live,B,_,C,_,rest⟩
    exact ⟨ud,xd,ua,xa,live,B,C,rest⟩
  rintro ⟨ud,xd,ua,xa,live,B,C,ub,xc,cut⟩
  exact ⟨ud,xd,ua,xa,live,B,(ordered_parts tr (tr _ (mem Pay) _ ub)).2,
    C,(ordered_parts tr (tr _ (mem Pay) _ xc)).2,ub,xc,cut⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
