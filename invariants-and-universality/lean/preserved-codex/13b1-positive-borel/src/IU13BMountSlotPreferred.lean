import IU13BMountSlotPhase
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

structure Preferred (p₁ : Policy e Clock νH) (I₀ E : M.obj) : Prop where
  start : M.mem (ready M (origin M)) I₀
  sub : M.sub I₀ p₁.reach
  own : ∀ x, M.mem x I₀ → M.mem x p₁.turns → M.mem (M.app p₁.first x) I₀
  other : ∀ x y, M.mem x I₀ → ¬M.mem x p₁.turns → M.mem y p₁.vertices →
    M.atPair p₁.edges x y → M.mem y I₀
  accepts : ∀ h, ∀ r : Loom.GStarRound M, Turn p₁ h r → M.mem (ready M h) I₀ → M.mem r.u E

theorem prefer (gate : Gate e νH E') (subset : M.sub E E') (choices : Choices e C)
    (sch : Scheme M (OfferedAt e C E) B₀₀ e.payload a₀.marks M.two Clock
      I Z₀ O append raw₀ typed P T J₀ I₀ Q₀ F₀ A₀ f₀ S₀ B₀ g₀)
    (init : M.mem (origin M) B₀₀.H) (won : M.mem (ready M (origin M)) I₀) :
    ∃ p₁ : Policy e Clock νH, Preferred p₁ I₀ E := by
  obtain ⟨A,mount,ext⟩ := phase_extend sch.mount subset
  obtain ⟨J,graph,allow⟩ := allow_edges sch.graph ext
  obtain ⟨R,K,F,L,f,S,B,g,pr,sub,link⟩ := preserve_choices allow sch.policies
  have data : RawTables M (OfferedAt e C E') (replaceA B₀₀ A) I Z₀ O append raw₀ := by
    obtain ⟨i,z,pa,m,rel,read,action,rr,rd⟩ := sch.data
    exact ⟨i,z,pa,m,rel,read,action,rr,rd⟩
  let p₁ : Policy e Clock νH := ⟨E',gate,C,choices,replaceA B₀₀ A,I,Z₀,O,append,raw₀,
    typed,P,T,J,R,K,F,L,f,S,B,g,⟨mount,sch.clk,data,sch.legal,graph,pr⟩,init,sub _ won⟩
  refine ⟨p₁,won,sub,fun x xi xt => (link x xi xt).2,?_,?_⟩
  · intro x y xi xt yp xy
    exact (sch.policies.open_other xi xt yp (allow.other _ _ (sch.policies.exactG.1 _ xi) xt xy)).1
  intro h r turn ri
  have small := link _ ri (sch.graph.history (h:=h) turn.hist).2
  have eq : M.app f (ready M h) = NodeCode.offered M h r := turn.move
  rw [eq] at small
  obtain ⟨y,ey,move⟩ := (sch.graph.first turn.hist (sch.policies.exactG.1 _ small.2)).mp small.1
  obtain ⟨r',_,_,eq',_,_,_,_,_,el,_⟩ :=
    (sch.mount.rows _ turn.hist _ (sch.key move).2.1).mp move
  have same := (ordered_inj (M:=M) (ordered_inj (M:=M) ey).2).2.trans eq'
  have id := (ordered_inj (M:=M) (ordered_inj (M:=M) same).2).2
  rw [id]
  exact el

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
