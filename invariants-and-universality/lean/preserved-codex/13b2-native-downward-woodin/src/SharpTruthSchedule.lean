import Iteration16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- One Tarski pass on an internal code/assignment domain.
A is the set of true atomic evaluations. L and R give implication
children, Q marks universal nodes, and H gives all instantiated bodies. -/
def sharpTruthStep (V : ZFCModel.{0}) (A L R Q H P i : V.obj) : Prop :=
  V.mem i A ∨
  (∃ a b, V.atPair L i a ∧ V.atPair R i b ∧ (V.mem a P → V.mem b P)) ∨
  (V.mem i Q ∧ ∀ j, V.atPair H i j → V.mem j P)

/-- Build the actual step operator on the internal powerset. -/
theorem sharp_truth_operator (V : ZFCModel.{0}) (D A L R Q H : V.obj) :
    ∃ f, V.Map f (V.power D) (V.power D) ∧
      ∀ P, V.mem P (V.power D) → ∀ i,
        V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i := by
  let s := push D (push A (push L (push R (push Q (V.env H)))))
  obtain ⟨f,z⟩ := V.relate (V.power D) (V.power D) s
    (fun u => ∀ i, V.mem i (u 1) ↔ V.mem i (u 2) ∧
      sharpTruthStep V (u 3) (u 4) (u 5) (u 6) (u 7) (u 0) i)
    (by unfold sharpTruthStep; int16410)
  change V.Rel (V.power D) (V.power D) f (fun P W => ∀ i, V.mem i W ↔
    V.mem i D ∧ sharpTruthStep V A L R Q H P i) at z
  refine ⟨f,z.map (fun P _ => ?_)⟩
  obtain ⟨W,b⟩ := V.cut D (push A (push L (push R (push Q (push H (V.env P))))))
    (fun u => sharpTruthStep V (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 0))
    (by unfold sharpTruthStep; int16410)
  change ∀ i, V.mem i W ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i at b
  exact ⟨W,(V.laws.power_spec _ _).mpr (fun i h => ((b i).mp h).1),b,
    fun Z _ c => V.laws.ext _ _ (fun i => (c i).trans (b i).symm)⟩

/-- Iterate the Tarski pass through actual internal omega, starting
with the empty valuation. No external standard-natural enumeration. -/
theorem sharp_truth_schedule (V : ZFCModel.{0}) (D A L R Q H : V.obj) :
    ∃ f u, V.Map u V.omega (V.power D) ∧ V.Runs f u V.empty ∧
      (∀ P, V.mem P (V.power D) → ∀ i,
        V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i) := by
  obtain ⟨f,hf,h⟩ := sharp_truth_operator V D A L R Q H
  have e : V.mem V.empty (V.power D) :=
    (V.laws.power_spec _ _).mpr (fun i x => (V.laws.empty_spec i x).elim)
  obtain ⟨u,hu,hr⟩ := V.iterate hf e
  exact ⟨f,u,hu,hr,h⟩

end IU13B2.Dyadic.InternalTree.Loom
