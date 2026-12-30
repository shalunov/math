import IU13BMountNearDuoImage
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

variable {Catalog Table mark : M.obj}

theorem domain_lt (prev : M.atPair e.atoms.domain w τ) (next : M.atPair e.atoms.domain u d)
    (edge : M.atPair e.atoms.exceeds u w) : M.mem τ d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,k,lt,_⟩ :=
    (e.ext.2 _ _ (pair_domain e.dm next).1 (pair_domain e.dm prev).1).mp edge
  rw [←map_at e.dm prev,←map_at e.dm next,map_at e.dm h,map_at e.dm k]
  exact lt

def Matched (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f Catalog Table Γ νH k s t A u d x : M.obj) :=
  ∃ X, M.Map X k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
    M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH) ∧
    LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Tree) k X (M.app f νH)
      (M.succ (M.app f νH)) x d (M.app e₁.payload x) (M.succ k) ∧
    ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog k s t X d x y ξ w

theorem match_rows
    (charged : Charged e₁ f Table Γ νH k s t c)
    (back : Back e₁ f Catalog Γ νH k s t A u d x)
    (ue : Entered e₁ f d (M.succ k) u) (xe : Entered e₁ f d k x)
    (dd : M.mem d (M.app f δ)) (cut : Shorter e₁ k u d x)
    (tag : M.mem (Symbol a₁ c (operand a₁ (M.succ k)) d) (M.app e₁.payload x)) :
    Matched e₁ f Catalog Table Γ νH k s t A u d x := by
  obtain ⟨X,xm,sub,hit,lo,hi,all⟩ := back
  have entry := charged X hit xm u ue.1 d dd x xe.1
    ⟨ue.2.1,xe.2.1,ue.2.2.1,xe.2.2.1,hi,_,_,ue.2.2.2,xe.2.2.2,cut.2.2.2.2⟩
    _ xe.2.2.2 tag
  exact ⟨X,xm,sub,hit,lo,hi,entry,all⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
