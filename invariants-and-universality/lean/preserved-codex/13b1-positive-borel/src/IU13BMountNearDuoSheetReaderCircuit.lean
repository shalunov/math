import IU13BMountNearDuoSheetReaderSnapshot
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

structure Circuit (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj)
    (A B : Snapshot M) (P F H g v ξ flag want : M.obj) : Prop where
  joint : JointMove p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ A.X A.f A.h A.i A.models A.labels A.charts A.turn
    P F H B.X g B.f v ξ B.models B.labels B.charts
  pick : Pick M Clock A.turn.n flag want
  turn : Ascending p₀ I₀ E₀ A.f B.f g A.h A.turn v flag want B.bit B.h B.turn A.i ξ B.i

include sys

theorem RunSystem.at_stage (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (nw : M.mem n M.omega) (atA : Aₛ.At U n) :
    Aₛ.Fits p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n := by
  obtain ⟨_,b,fit⟩ := (sys.valid ok run _ nw).snapshot
  exact Snapshot.same b atA ▸ fit

theorem RunSystem.circuit (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (nw : M.mem n M.omega) (atA : Aₛ.At U n) (atB : Bₛ.At U (M.succ n)) :
    ∃ P F H g v ξ flag want, Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want := by
  have fit := sys.at_stage ok run nw atA
  obtain ⟨_,_,log⟩ := run
  have qd := (log.1.2 _ nw).1
  have dr := log.2.2 _ nw
  unfold Snapshot.At Snapshot.key at atA
  rw [atA] at qd dr
  obtain ⟨b,inp⟩ := feed M Clock z Aₛ.turn.n
  obtain ⟨P,F,H,N,g,h,v,ξ,ms,ls,cs,_,joint,⟨flag,want,x,y,k,r,eq,pick,_,turn,_⟩,dd⟩ :=
    sys.book.read fit.chart qd inp
  have got : Snapshot.At U (M.succ n) ⟨x,N,h,y,k,ms,ls,cs,r⟩ := (dr.unique dd).trans eq
  rw [Snapshot.same atB got]
  exact ⟨P,F,H,g,v,ξ,flag,want,joint,pick,turn⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

