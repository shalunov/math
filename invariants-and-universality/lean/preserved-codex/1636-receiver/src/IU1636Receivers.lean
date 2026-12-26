import IU1636Locked
import IU1636PropTest
import IU1636PropPower

/-! §16.3.6, conditional receivers. Each forcing result uses its own
algebra. Ordinary use of a statement has truth algebra Prop. No
evaluation of arbitrary joins by an ultrafilter is assumed. -/
noncomputable section
namespace IU.Model1636
open Cardinal EastonBV EastonGround IU1631 IU.Root IU.Root.Ch17.JointGroups
variable {B : Type} [CompleteBooleanAlgebra B]

/-- After adding reals, the list itself consists of names. -/
def NamedSequences (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∃ f : Labels → ℕ → IU1632.Index B Labels, Function.Surjective f

theorem sequences_after_ccc [Nontrivial B] (hp : lam ^ ℵ₀ = lam)
    {W : Name B} (h : Realized W) : NamedSequences B := by
  have htr := (((exactTransfer lam uncountable_lam.le).1 B).2.2 h.2.1).2 h.1 hp
  have hm : #(ℕ → IU1632.Index B Labels) = lam := by
    rw [mk_arrow,lift_id,lift_id,mk_nat]
    exact (congrArg (fun c : Cardinal.{0} => c ^ ℵ₀) htr.count).trans hp
  obtain ⟨e⟩ := Cardinal.eq.mp (label_card.trans hm.symm)
  exact ⟨e,e.surjective⟩

def FinalData (B : Type) [CompleteBooleanAlgebra B] (L : IntervalLadderSystem lam nu) : Prop :=
  ∃ W : Name B, Realized W ∧ NamedSequences B ∧ GuessTruth B L

theorem realization_step (L : IntervalLadderSystem lam nu)
    (ch : Cardinal.continuum = nu)
    (hν : (2 : Cardinal.{0}) ^ nu = theta) (hΛ : (2 : Cardinal.{0}) ^ lam = theta)
    (hv : (systemAt lam).v lam = ↑(1 : Cardinal.{0})) :
    ∃ (D : Type) (_ : CompleteBooleanAlgebra D) (_ : Nontrivial D), FinalData D L := by
  obtain ⟨D,inst,nt,W,hW⟩ := realize_published ch hν hΛ hv
  exact ⟨D,inst,nt,W,hW,sequences_after_ccc (countable_power_of_ch ch) hW,
    guess_after_ccc regular_lam uncountable_lam L hW.1⟩

theorem after_graph_published
    (ch : Cardinal.continuum = nu)
    (hν : (2 : Cardinal.{0}) ^ nu = theta) (hΛ : (2 : Cardinal.{0}) ^ lam = theta)
    (L : IntervalLadderSystem lam nu)
    (G : GraphCode lam) (hG : ∀ H : GraphCode lam, Nonempty (H.graph ↪g G.graph)) :
    ∃ (D : Type) (_ : CompleteBooleanAlgebra D) (_ : Nontrivial D), FinalData D L :=
  realization_step L ch hν hΛ (graph_value ch G hG)

theorem receive_realization {L : IntervalLadderSystem lam nu} (h : Intermediate Prop L) :
    ∃ (D : Type) (_ : CompleteBooleanAlgebra D) (_ : Nontrivial D), FinalData D L := by
  obtain ⟨hch,hν,hΛ,_,_,hs⟩ := h
  have ch := two_power_aleph0.symm.trans (prop_power hch)
  exact realization_step L ch (prop_power hν) (prop_power hΛ) ((prop_one (countable_power_of_ch ch)).mp hs)

theorem receive_hosts {L : IntervalLadderSystem lam nu} (h : FinalData Prop L) :
    Coexistence := by
  obtain ⟨W,⟨_,_,hc,_,hν,hΛ,_,hf,hu,_⟩,_,_⟩ := h
  exact coexistence_of_named_test (prop_continuum hc) (prop_power hν) (prop_power hΛ) L W hf hu

#check @receive_locked
#check @receive_realization
#check @receive_hosts
#print axioms receive_locked
#print axioms receive_realization
#print axioms receive_hosts
#print axioms after_graph_published
end IU.Model1636
