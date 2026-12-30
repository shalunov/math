import IU13BMountNearDuoSheetReaderBasedPlay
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

theorem StageLevel.insideδ (stage : StageLevel p₀ I₀ E₀ d u R Z P F) :
    M.mem δ P := by
  have r := (stage.cut.arrow.1.2 _ stage.kit.stock.dx).1
  rwa [stage.fix] at r

def Appended (M : ZFCModel.{0}) (a b j v : M.obj) :=
  (∀ k, M.mem k j → M.app b k = M.app a k) ∧ M.app b j = v

variable {models' labels' : M.obj}
theorem Passage.based
    (way : Passage p₀ I₀ E₀ d u R Z X N f h g h₀ r₁ i)
    (wood : Woodin M δ)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (past : BasedTape p₀ Γ Catalog d Z τ₀ w₀ X f h₀ r₁.n i models labels)
    (fix : ∀ z, M.mem z i → M.app g z = z)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀)
    (out : Guarded p₀ I₀ E₀ d u R Z N h y r₂ k₀)
    (src : BasedSource e₁ Γ Catalog d Z τ₀ w₀ P r₁.n r₁.k r₁.s r₁.t v ξ H)
    (issuer : StageLevel p₀ I₀ E₀ d u R Z P F)
    (cut : CommonCut M δ k₀ P N ξ β C B)
    (ms : Appended M models models' r₁.n P) (ls : Appended M labels labels' r₁.n H) :
    BasedTape p₀ Γ Catalog d Z τ₀ w₀ N h y r₂.n k₀ models' labels' := by
  intro j jn
  obtain ⟨r,slot⟩ := out.history _ jn
  rw [ans.date] at jn
  rcases (M.mem_succ _ _).mp jn with old|last
  · obtain ⟨r',entry,Q,K,τ,z,A,D,mq,lk,source,tq,_,dq,_,prev⟩ := past _ old
    have same := unique_slot out.toSitting slot.saved (way.inheritSlot ans old entry)
    subst r
    exact ⟨_,slot,Q,K,τ,z,A,D,mq.trans (ms.1 _ old).symm,lk.trans (ls.1 _ old).symm,
      source,tq,way.next.cut.target,dq,way.next.insideδ,prev.forward wood now way fix ans⟩
  subst j
  have same := unique_slot (r₃ := NativeGstar.withRaw (shiftAnswer M g r₁ v) x)
    out.toSitting slot.saved ans.last
  subst r
  exact ⟨_,slot,P,H,ξ,β,C,B,ms.2.symm,ls.2.symm,src,issuer.cut.target,way.next.cut.target,
    issuer.insideδ,way.next.insideδ,cut⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

