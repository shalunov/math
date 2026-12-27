import FixedRestriction
/-! One further refinement inside the same chosen filter simultaneously
settles all the commitment labels and retains the original formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {A : Stock V} {N π f d r D R a b I X K : V.obj}

structure Settled (A : Stock V) (N d r D R I X K a : V.obj) : Prop where
  decision : Decision A N d r D R a
  support : Support A D R I X
  fixed : Fixed V a X
  labels : Restriction V a X K

theorem settle (g : Generic (first V) G) (ha : a ∈ G)
    (stored : Stored A π f d r D R) (h : Decision A N d r D R a) :
    ∃ I X K b, b ∈ G ∧ Refines (first V) b a ∧ Settled A N d r D R I X K b := by
  obtain ⟨I,X,u⟩ := support_exists (A := A) stored.sub stored.roster
  obtain ⟨t,ht,c⟩ := meet_inputs g u.reals u.count
  obtain ⟨b,hb,l,z⟩ := g.directed a ha t ht
  have v : Fixed V b X := by
    refine fixes (g.valid b hb) ?_
    intro x hx
    obtain ⟨y,w⟩ := c x hx
    exact ⟨y,z.2.2 _ w⟩
  obtain ⟨K,k⟩ := restricted v
  exact ⟨I,X,K,b,hb,l,h.mono l,u,v,k⟩

theorem Settled.mono (w : Settled A N d r D R I X K a) (l : Refines (first V) b a) :
    Settled A N d r D R I X K b :=
  ⟨w.decision.mono l,w.support,(w.fixed.below l).1,w.labels.below w.fixed l⟩

theorem Settled.forces_labels (w : Settled A N d r D R I X K a)
    {i s H x : V.obj} (hi : V.mem i V.omega)
    (row : V.atPair R i (V.ordered s H)) (hx : V.mem x H) :
    V.mem (V.app K x) (C V) ∧ V.atPair a x (V.app K x) ∧
    ForcesValue V a x (V.app K x) ∧
    ∀ b, Refines (first V) b a →
      Decision A N d r D R b ∧ V.atPair b x (V.app K x) ∧ ForcesValue V b x (V.app K x) := by
  have v := w.support.row_input hi row hx
  refine ⟨(w.labels.1.2 _ v).1,w.labels.2.1 _ (w.labels.1.2 _ v).2,?_,?_⟩
  · rw [w.labels.2.2.2 _ v]
    exact (w.fixed.2 _ v).2.2
  · intro b l
    have t := w.mono l
    rw [t.labels.2.2.2 _ v]
    exact ⟨t.decision,(t.fixed.2 _ v).2⟩

end IU13B2.Dyadic.FixLabels
