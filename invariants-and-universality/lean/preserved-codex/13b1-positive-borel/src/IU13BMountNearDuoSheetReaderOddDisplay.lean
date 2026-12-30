import IU13BMountNearDuoSheetReaderOddValues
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

theorem MarkOdd.located (odd : MarkOdd M Clock I)
    (clk : HistoryMark.GStarBinaryClock M Clock) : M.sub I M.omega := by
  intro i ii
  obtain ⟨j,jw,rfl⟩ := (odd _).mp ii
  exact M.laws.infinity.1.2 _ (clk.1.2 _ jw).1

include ex it book odd
theorem Execution.display (start : Current.At M Tree M.empty M.empty M.empty) :
    AtOdd M L A I W' Tree p := by
  intro i f ii h
  have tr := it.full.tree
  have iw := odd.located it.net.clk _ ii
  have room : M.mem Tree (M.app L M.empty) := by rw [it.base]; exact ex.tape.2.2
  have node : ∃ s t u, M.app W' i = M.ordered (M.ordered s t) u ∧
      M.sub s (M.app f p) ∧ Current.At M (M.app f Tree) s t u := by
    obtain ⟨j,jw,rfl⟩ := (odd _).mp ii
    rcases index_split ex.ok jw with rfl|⟨n,nw,rfl⟩
    · refine ⟨_,_,_,book.blank,fun _ e => (M.laws.empty_spec _ e).elim,?_⟩
      rw [it.net.clk.2.1] at h
      rw [tr.unique _ _ _ _ h it.one_chart.1,it.one_chart.2.2 _ ex.tape.2.2]
      exact start
    obtain ⟨S,B,P,F₀,H,g,v,ξ,π,s⟩ := ex.select nw
    obtain ⟨_,_,c⟩ := s.2.2.2.1
    have row := c.row (ex.fit nw s.1)
    have ar := ((Execution.crown ex it n nw).at_key s.1 s.2.1).2
    rw [row.chart] at ar
    have eq := tr.unique _ _ _ _ h ar
    have fix := c.joint.2.2.2.2.1.2.2.1 _ ex.tape.1
    have a := Selected.node ex s nw
    rw [eq,fix]
    exact ⟨_,_,_,OddBook.selected ex book nw s,a.1,a.2.1⟩
  obtain ⟨s,t,u,e,b,c⟩ := node
  refine ⟨s,t,u,e,b,c,?_⟩
  rw [e]
  exact row_in tr room iw (it.root _ iw (fun z => odd.zero (z ▸ ii))) h c
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

