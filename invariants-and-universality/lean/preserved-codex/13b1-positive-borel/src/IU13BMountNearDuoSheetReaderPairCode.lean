import IU13BMountNearDuoSheetReaderCircuit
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

theorem coded_two (P : (Nat → M.obj) → Snapshot M → Snapshot M → Prop)
    (test : CodeWith M (fun q =>
      ∃ b X f h i ms ls cs n j k t u w x s b' X' f' h' i' ms' ls' cs' n' j' k' t' u' w' x' s',
        P q ⟨b,X,f,h,i,ms,ls,cs,⟨n,j,k,t,u,w,x,s⟩⟩
          ⟨b',X',f',h',i',ms',ls',cs',⟨n',j',k',t',u',w',x',s'⟩⟩)) :
    CodeWith M (fun q => ∃ A B, P q A B) := by
  apply test.congr
  intro q
  constructor
  · rintro ⟨b,X,f,h,i,ms,ls,cs,n,j,k,t,u,w,x,s,b',X',f',h',i',ms',ls',cs',n',j',k',t',u',w',x',s',a⟩
    exact ⟨⟨b,X,f,h,i,ms,ls,cs,⟨n,j,k,t,u,w,x,s⟩⟩,⟨b',X',f',h',i',ms',ls',cs',⟨n',j',k',t',u',w',x',s'⟩⟩,a⟩
  rintro ⟨⟨b,X,f,h,i,ms,ls,cs,⟨n,j,k,t,u,w,x,s⟩⟩,⟨b',X',f',h',i',ms',ls',cs',⟨n',j',k',t',u',w',x',s'⟩⟩,a⟩
  exact ⟨b,X,f,h,i,ms,ls,cs,n,j,k,t,u,w,x,s,b',X',f',h',i',ms',ls',cs',n',j',k',t',u',w',x',s',a⟩

theorem choose_internal {P : M.obj → M.obj → Prop} (A : M.obj)
    (code : CodeWith M (fun q => P (q 1) (q 0)))
    (all : ∀ n, M.mem n A → ∃ x, P n x) :
    ∃ Y G, M.Map G A Y ∧ ∀ n, M.mem n A → P n (M.app G n) := by
  obtain ⟨Y,sub,_,_,w⟩ := CodeWith.pool (Q := P) code A
  obtain ⟨_,r⟩ := CodeWith.rel (Q := P) code A Y
  exact ⟨Y,select r (fun n nw => w n (sub _ nw) (all n nw))⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

