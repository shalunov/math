import IU13BMountNearDuoSheetReaderSupported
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
variable {π : M.obj}

def Forwarded (p₀ : Policy e₁ Clock νH) (Z X f h₀ i models labels charts : M.obj)
    (r₁ : Loom.GStarRound M) (P F H π : M.obj) :=
  (∃ a, Pinned p₀ Z ⟨a,X,f,h₀,i,models,labels,charts,r₁⟩ P F H π) ∧
    (r₁.k ≠ M.empty → ∃ τ, Supported M δ (M.app models r₁.l) X P π τ i)

theorem code_forwarded (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (Z : M.obj) (X f h₀ i ms ls cs n l k t u w x s P F H π : Nat) :
    CodeWith M (fun q => Forwarded p₀ Z (q X) (q f) (q h₀) (q i) (q ms) (q ls) (q cs)
      ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩ (q P) (q F) (q H) (q π)) := by
  unfold Forwarded
  apply CodeWith.both
  · apply CodeWith.some
    apply code_pinned ok p₀
  apply CodeWith.imp
  · unfold Ne
    playcode ok
  have c : CodeWith M (fun q => ∃ Q τ, Q = M.app (q ms) (q l) ∧
      Supported M δ Q (q X) (q P) (q π) τ (q i)) := by
    apply CodeWith.some
    apply CodeWith.some
    apply CodeWith.both
    · playcode ok
    apply code_supported ok a₁.inc.1.1
  exact c.congr fun _ => ⟨fun ⟨_,τ,rfl,h⟩ => ⟨τ,h⟩,fun ⟨τ,h⟩ => ⟨_,τ,rfl,h⟩⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


