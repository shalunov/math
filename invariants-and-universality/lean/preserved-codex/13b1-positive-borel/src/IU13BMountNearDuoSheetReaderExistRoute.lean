import IU13BMountNearDuoSheetReaderRoutes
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

include ex
theorem Execution.straight (iw : M.mem i M.omega) :
    ∃ X m f, Straight M Clock U G i X m f := by
  obtain ⟨A,a,_⟩ := (ex.system.valid ex.ok ex.run _ iw).snapshot
  rcases index_split ex.ok iw with e|⟨n,nw,e⟩
  · exact ⟨_,_,A.f,A,a,rfl,rfl,.inl ⟨e,rfl⟩⟩
  obtain ⟨_,_,_,_,_,g,_,_,π,c⟩ := ex.select nw
  exact ⟨_,_,g,A,a,rfl,rfl,.inr ⟨n,π,nw,e,c.2.2.1⟩⟩

theorem Execution.fork (iw : M.mem i M.omega) :
    ∃ X m f, Fork M Clock U G i X m f := by
  obtain ⟨A,B,_,_,_,g,_,_,π,c⟩ := ex.select iw
  by_cases h : A.turn.k = M.empty
  · obtain ⟨f,id⟩ := ident M (M.app B.models (M.succ i))
    exact ⟨_,_,f,A,B,c.1,c.2.1,rfl,.inl ⟨h,rfl,id⟩⟩
  exact ⟨_,_,π,A,B,c.1,c.2.1,rfl,.inr ⟨h,rfl,g,c.2.2.1⟩⟩

theorem Execution.route (jw : M.mem j M.omega) :
    ∃ X m f, Route M Clock (M.app V μ) U G j X m f := by
  obtain ⟨i,iw,which⟩ := ex.system.clk.2.2.2.2 _ jw
  rcases index_split ex.ok iw with e|⟨n,nw,e⟩
  · rw [e,ex.system.clk.2.1] at which
    obtain ⟨f,id⟩ := ident M (M.app V μ)
    exact ⟨_,_,f,.inl ⟨which,rfl,rfl,id⟩⟩
  rw [e] at which
  rcases which with even|odd
  · obtain ⟨X,m,f,h⟩ := ex.straight nw
    exact ⟨X,m,f,.inr ⟨n,nw,.inl ⟨even,h⟩⟩⟩
  obtain ⟨X,m,f,h⟩ := ex.fork nw
  exact ⟨X,m,f,.inr ⟨n,nw,.inr ⟨odd,h⟩⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

