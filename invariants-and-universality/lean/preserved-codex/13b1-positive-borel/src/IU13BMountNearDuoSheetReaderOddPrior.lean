import IU13BMountNearDuoSheetReaderOddDisplay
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

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}

variable (book : OddBook M Clock U I W' R₀)
variable (odd : MarkOdd M Clock I)

include ex book
theorem OddBook.link (nw : M.mem n M.omega)
    (s : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π)
    (pos : Aₛ.turn.k ≠ M.empty) :
    ∃ a b c k, M.app W' (M.succ (M.app Clock Aₛ.turn.l)) = M.ordered (M.ordered a b) c ∧
      Loom.GStarPred M Aₛ.turn.k k Aₛ.turn.t b ∧ M.sub (M.app π c) H := by
  have lw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ (Selected.pointer ex s nw pos)
  rcases index_split ex.ok lw with z|⟨j,jw,e⟩
  · obtain ⟨C,atC,_⟩ := (ex.system.valid ex.ok ex.run _ M.laws.infinity.1.1).snapshot
    have step := (Selected.first_link ex s nw pos z atC).1
    rw [z]
    exact ⟨_,_,_,_,book.blank,step.predecessor,step.carried⟩
  obtain ⟨C,D,P',F',H',g',v',ξ',π',prev⟩ := ex.select jw
  have step := (Selected.prior_link ex s nw pos jw e prev).1
  rw [e]
  exact ⟨_,_,_,_,OddBook.selected ex book jw prev,step.predecessor,step.carried⟩

include odd it
theorem OddBook.member (start : Current.At M Tree M.empty M.empty M.empty) (ii : M.mem i I) :
    M.mem (M.app W' i) (M.app L i) := by
  have iw := odd.located it.net.clk _ ii
  obtain ⟨_,e⟩ := it.full.tree.arrow _ _ M.laws.infinity.1.1 iw
    (.inr (it.root _ iw (fun h => odd.zero (h ▸ ii))))
  obtain ⟨_,_,_,_,_,_,h⟩ := Execution.display ex it book odd start _ _ ii e
  exact h
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

