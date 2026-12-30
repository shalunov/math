import IU13BMountNearAllStarts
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

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

def UniformPreferred (e : Equipped a₀ Tree Subtype High Cap) (Clock νH : M.obj) :=
  ∃ p : Policy e Clock νH, ∃ I₀ L, Preferred p I₀ L ∧ ∀ u, M.mem u L → Placed e u ∧ Everywhere e u

theorem AllRanks.split (strong : AllRanks e L E') (gate : Gate e νH E) (wood : Woodin M δ)
    (clk : NativeGstar.GStarBinaryClock M Clock)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    UniformPreferred e Clock νH ∨ ∃ (A : M.obj) (host : Ground M δ W Clock), Choices e A ∧
      host.atoms = OfferedAt e A E' ∧ host.payload = e.payload ∧ host.marks = a₀.marks := by
  obtain ⟨a,ca⟩ := e.choices
  obtain ⟨book,I,Z,O,append,raw,R,P,T,J,G,K,F,A,f,S,B,g,sch,hh,_,split⟩ :=
    select_policies (OfferedAt e a E') M.two clk e.pm e.auth
  rcases split with won|safe
  · obtain ⟨p,law⟩ := prefer gate (fun u hu => (gate.accepts _).mpr
      ⟨(strong.exact hu).1,(strong.exact hu).2.1 _ gate.bound gate.above⟩) ca sch hh won.2.1
    left
    exact ⟨p,G,E',law,fun _ h => ⟨(strong.exact h).2.2,(strong.exact h).2.1⟩⟩
  have two := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨host,ha,_,hp,hr,_⟩ := sch.prepare a₀.inc a₀.stages e.bx e.sub
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ two) e.dm (strong.starts a wood low empty) safe.1
  exact .inr ⟨a,host,ca,ha,hp,hr⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
