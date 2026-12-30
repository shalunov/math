import IU13BMountSlotMinimum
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


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}
variable {E' : M.obj}

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' : M.obj}

def HasPreferred (e : Equipped a₀ Tree Subtype High Cap) (Clock νH : M.obj) :=
  ∃ p : Policy e Clock νH, ∃ I₀ L, Preferred p I₀ L ∧ ∀ u, M.mem u L → Placed e u

theorem stock_split (gate : Gate e νH E) (st : Stock e E E') (wood : Woodin M δ)
    (clk : NativeGstar.GStarBinaryClock M Clock)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    HasPreferred e Clock νH ∨ ∃ (A : M.obj) (host : Ground M δ W Clock), Choices e A ∧
      host.atoms = OfferedAt e A E' ∧ host.payload = e.payload ∧ host.marks = a₀.marks := by
  obtain ⟨a,ca⟩ := e.choices
  obtain ⟨book,I,Z,O,append,raw,R,P,T,J,G,K,F,A,f,S,B,g,sch,hh,_,split⟩ :=
    select_policies (OfferedAt e a E') M.two clk e.pm e.auth
  rcases split with won|safe
  · obtain ⟨p,law⟩ := prefer gate (fun u hu => ((st u).mp hu).1) ca sch hh won.2.1
    left
    exact ⟨p,G,E',law,fun _ h => ((st _).mp h).2.2⟩
  have two := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨host,ha,_,hp,hr,_⟩ := sch.prepare a₀.inc a₀.stages e.bx e.sub
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ two) e.dm (stock_roots gate st a wood low empty) safe.1
  exact .inr ⟨a,host,ca,ha,hp,hr⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
