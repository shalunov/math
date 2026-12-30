import IU13BMountNearDuoSheetReaderBasedForward
import IU13BMountNearDuoSheetReaderCodePlay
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

def RecordGraph (M : ZFCModel.{0}) (a n : M.obj) := ∃ b, M.Map a n b

theorem RecordGraph.append (m : RecordGraph M a n) (v : M.obj) :
    ∃ b, RecordGraph M b (M.succ n) ∧ Appended M a b n v := by
  obtain ⟨_,ma⟩ := m
  obtain ⟨b,mb,old,new⟩ := Hierarchy.extend_map ma v
  exact ⟨b,⟨_,mb⟩,old,new⟩

theorem first_graph (M : ZFCModel.{0}) (v : M.obj) :
    ∃ b, RecordGraph M b M.one ∧ M.app b M.empty = v := by
  have z : RecordGraph M M.empty M.empty := ⟨M.empty,Calculus.empty_map M _⟩
  obtain ⟨b,m,_,h⟩ := z.append v
  exact ⟨b,m,h⟩

def Recorded (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i models labels : M.obj) :=
  BasedPlay p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ r₁ i models labels ∧
    RecordGraph M models r₁.n ∧ RecordGraph M labels r₁.n

theorem code_recorded (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (X f h n l k t u w x s i models labels : Nat) :
    CodeWith M (fun q => Recorded p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q X) (q f) (q h)
      ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩ (q i) (q models) (q labels)) := by
  unfold Recorded RecordGraph
  apply CodeWith.both (code_play ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h n l k t u w x s i models labels)
  playcode ok

theorem InPlay.recorded
    (live : InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i)
    (tape : BasedTape p₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁.n i models labels)
    (mm : RecordGraph M models r₁.n) (lm : RecordGraph M labels r₁.n) :
    Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels := by
  have now := live.turn.valid
  exact ⟨⟨(moving_stage_iff now.stage live.turn.room).mpr ⟨now.stage,live.turn.room⟩,
    now.move,now.older,now.book.below,now.book.image.2.1,tape,live.played⟩,mm,lm⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

