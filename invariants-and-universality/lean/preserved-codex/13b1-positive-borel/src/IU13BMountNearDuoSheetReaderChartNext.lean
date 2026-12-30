import IU13BMountNearDuoSheetReaderChartHistory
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

theorem Passage.advance_charts
    (way : Passage p₀ I₀ E₀ d u R Z X N f h g h₀ r₁ i)
    (past : ChartHistory p₀ Γ Catalog d Z f h₀ r₁.n i models labels charts)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀)
    (out : Guarded p₀ I₀ E₀ d u R Z N h y r₂ k₀)
    (src : ChartAt e₁ Γ Catalog d Z P H F r₁.k r₁.s r₁.t v)
    (ms : Appended M models models' r₁.n P) (ls : Appended M labels labels' r₁.n H)
    (ma : RecordGraph M charts' (M.succ r₁.n)) (fs : Appended M charts charts' r₁.n F) :
    ChartHistory p₀ Γ Catalog d Z h y r₂.n k₀ models' labels' charts' := by
  refine ⟨ans.date.symm ▸ ma,?_⟩
  intro j jn nz
  obtain ⟨r,slot⟩ := out.history _ jn
  rw [ans.date] at jn
  rcases (M.mem_succ _ _).mp jn with old|last
  · obtain ⟨r',entry,Q,K,G,mq,lk,fg,source⟩ := past.2 _ old nz
    have same := unique_slot out.toSitting slot.saved (way.inheritSlot ans old entry)
    subst r
    exact ⟨_,slot,Q,K,G,mq.trans (ms.1 _ old).symm,lk.trans (ls.1 _ old).symm,
      fg.trans (fs.1 _ old).symm,source⟩
  subst j
  have same := unique_slot (r₃ := NativeGstar.withRaw (shiftAnswer M g r₁ v) x)
    out.toSitting slot.saved ans.last
  subst r
  exact ⟨_,slot,P,H,F,ms.2.symm,ls.2.symm,fs.2.symm,src⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
