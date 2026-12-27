import MovingCone824
import PlayCode824

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed
namespace Brief824.Degree
open Relative PlayCode
universe u
variable {M : Sets.{u}}

/-- Pairs are ordered with the parameter first and the play second. -/
theorem payoff_graph (h : ZF M) {p : M.obj} (cp : code M p) :
    ∃ P, ∀ r x, real M r → real M x → (M.atPair P r x ↔ I M p x r) := by
  let A := modelOf h
  obtain ⟨R,g⟩ := h.cantor_exists
  obtain ⟨a,t⟩ := Address.index_total h (Indexed.two h).property h.zero_nat
  let j : N A := ⟨a,t.2.2.1⟩
  obtain ⟨P,e⟩ := sep (M:=A) (prodBound M R R)
    (nodeD h cp (Num.const j) (V.root A))
  refine ⟨P,?_⟩
  intro r x rr rx
  refine (e (M.ordered r x)).trans ((and_iff_right
    (bounded_pair h ((g _).mpr rr) ((g _).mpr rx))).trans ?_)
  change PlayCode.node A p j (A.ordered r x) ↔ _
  unfold PlayCode.node PlayCode.first PlayCode.second
  erw [fst_pair (M:=A) (x:=r) (y:=x),snd_pair (M:=A) (x:=r) (y:=x)]
  change (∃ U, Circuit.correct M p (graphOf (bit (streamReal A x)))
    (graphOf (bit (streamReal A r))) U ∧ M.mem a U) ↔ _
  erw [graph_streamReal (M:=A) h rx,graph_streamReal (M:=A) h rr]
  constructor
  · rintro ⟨U,⟨s,b⟩,i⟩
    exact ⟨U,a,s,t,i,b⟩
  · rintro ⟨U,l,s,k,i,b⟩
    exact ⟨U,⟨s,b⟩,Address.index_unique h k t ▸ i⟩
end Brief824.Degree
