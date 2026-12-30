import IU13BMountNearDuoSheetReaderMemory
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

def Birth (p₀ : Policy e₁ Clock νH) (I₀ E₀ d Z u τ₀ w₀ : M.obj) (A : Snapshot M) :=
  M.app A.models M.empty = Z ∧ M.app A.labels M.empty = M.empty ∧
    ∃ r : Loom.GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.u = u ∧
      r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
      Following p₀ I₀ E₀ (origin M) r A.f A.X d τ₀ w₀ M.empty A.bit A.bit A.h A.turn A.i

include sys in
theorem RunSystem.birth (run : LoggedRun M Clock K D left right z U)
    (atA : Aₛ.At U M.empty) : Birth p₀ I₀ E₀ d Z u τ₀ w₀ Aₛ := by
  obtain ⟨P,g,ms,ls,cs,first,lab,r,turn,n,eu,k,s,t,l,q⟩ := sys.keys
  obtain ⟨a,init,log⟩ := run
  have start : ∃ b, InitialKey p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ P g ms ls cs r b a := by
    rcases init with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨_,q⟩
    exact ⟨_,l⟩
  obtain ⟨b,y,r₂,i,eq,_,follow⟩ := start
  have atB : Snapshot.At U M.empty ⟨b,P,g,y,i,ms,ls,cs,r₂⟩ := log.2.1.trans eq
  rw [Snapshot.same atA atB]
  exact ⟨first,lab,r,turn,n,eu,k,s,t,follow⟩

theorem Birth.memory (b : Birth p₀ I₀ E₀ d Z u τ₀ w₀ Aₛ) :
    ∃ l, Memory p₀ M.empty l M.empty M.empty w₀ Aₛ.bit M.empty Aₛ := by
  obtain ⟨_,_,r,_,n,_,k,s,t,f⟩ := b
  refine ⟨r.l,M.app Aₛ.f r.u,?_⟩
  have a := f.growth.step.prior.last
  change M.atPair _ r.n (Loom.packet ⟨r.n,r.l,r.k,r.t,M.app Aₛ.f r.u,w₀,Aₛ.bit,r.s⟩) at a
  rwa [n,k,s,t] at a

theorem Circuit.memory
    (c : Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want) :
    Memory p₀ Aₛ.turn.n Aₛ.turn.l Aₛ.turn.k Aₛ.turn.t v Bₛ.bit Aₛ.turn.s Bₛ :=
  ⟨M.app g Aₛ.turn.u,c.turn.last⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

