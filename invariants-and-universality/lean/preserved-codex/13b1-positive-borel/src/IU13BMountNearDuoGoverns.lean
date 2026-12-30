import IU13BMountNearDuoTagged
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

def Governs (N : ZFCModel.{0}) (Z Ω R Sat L Pay Table T k ν η q p δ Types Dom Ar F Γ pair z₀ z₁ K c : N.obj) :=
  ∀ X, N.atPair T pair X → N.Map X k Γ → ∀ u, N.mem u Types → ∀ d, N.mem d δ →
    ∀ x, N.mem x Types → Accepts N Z Ω R Sat L Pay T k ν q p Dom Ar F X d x u →
    ∀ B, N.atPair Pay x B → Tagged N z₀ z₁ K d c B →
    LowerRecord N Z Ω R Sat L Pay Table T k X ν η x d B q

theorem governs_code (Z Ω R Sat L Pay Table T k ν η q p δ Types Dom Ar F Γ pair z₀ z₁ K c : Nat) :
    Scope.codesIn (fun N _ r => Governs N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r Table) (r T) (r k) (r ν) (r η) (r q) (r p) (r δ) (r Types) (r Dom) (r Ar) (r F) (r Γ) (r pair) (r z₀) (r z₁) (r K) (r c)) := by
  refine Scope.ciChange (Scope.ciAll (Scope.ciImp (Scope.ciEntry (T+1) (pair+1) 0)
    (Scope.ciImp (Scope.ciMap 0 (k+1) (Γ+1))
    (Scope.ciBall (Types+1) (Scope.ciBall (δ+2) (Scope.ciBall (Types+3) (Scope.ciImp (accepts_code (Z+4) (Ω+4) (R+4) (Sat+4) (L+4) (Pay+4) (T+4) (k+4) (ν+4) (q+4) (p+4) (Dom+4) (Ar+4) (F+4) 3 1 0 2)
    (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+5) 1 0)
    (Scope.ciImp (tagged_code (z₀+5) (z₁+5) (K+5) 2 (c+5) 0)
    (lowerRecord_code (Z+5) (Ω+5) (R+5) (Sat+5) (L+5) (Pay+5) (Table+5) (T+5) (k+5) 4 (ν+5) (η+5) 1 2 0 (q+5)))))))))))) ?_
  intro N U tr r mem
  constructor
  · intro h X tx xm u ut d dd x xt ac B xb
    exact h X (ordered_parts tr (tr _ (mem T) _ tx)).2 tx xm u ut d dd x xt ac
      B (ordered_parts tr (tr _ (mem Pay) _ xb)).2 xb
  exact fun h X _ tx xm u ut d dd x xt ac B _ xb => h X tx xm u ut d dd x xt ac B xb

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
