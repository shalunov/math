import SuccessorJoin1634

/-! The entrypoint from GCH selects a graph and its ladder system.
Its final implication is a receiver for the successive extension.
The existential assertion of §16.3.4(b) for the positive ending is open. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonGround EastonBV IU1631 IU.Model1636 IU.Root.Ch17.JointGroups

theorem last_step {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B]
    {W : Name B} (hw : Realized W) : Positive W :=
  positive (of_realized hw)

theorem ready_at_graph (h : GCH₀) :
    M3Result ∧ PlainResult ∧
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (succ nu) g.host ∧ GraphResult g L ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] [Nontrivial B]
        (j : CompleteLatticeHom (PosetRO g.Full) B) (W : Name B),
        Function.Injective j → CompositeInput W → FinalComparison (g := g) j W := by
  obtain ⟨m,p,_⟩ := actual_comparisons h
  obtain ⟨g,L,hn,hsg,hs,hc,hcc,hu,hi⟩ :=
    receive_locked h (fun {_ _ _} hh => IU1635.uni_locked_block_complete _ _ _ hh)
  exact ⟨m,p,g,L,hn,hsg,hs,hc,hcc,hu,graph_at h hs hc hcc hu hi,
    fun _ _ _ j _ hj hw => apply_composite h hi j hj hw⟩

end IU1634.FaceRead
