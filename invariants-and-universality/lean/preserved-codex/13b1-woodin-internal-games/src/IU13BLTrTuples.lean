import IU13BLTrMaps

/-! Every target tuple is a genuine map. The transported tuple set
is nonempty and closed under single-coordinate substitutions. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {X N j n W U : M.obj}

def GraphTuples (M : ZFCModel.{0}) (n W U : M.obj) :=
  (∀ s, M.mem s U → M.Map s n W) ∧
  (∃ s, M.mem s U) ∧
  ∀ i, M.mem i n → ∀ s, M.mem s U → ∀ x, M.mem x W →
    ∃ t, M.mem t U ∧ GraphOff M n i s t ∧ M.atPair t i x

theorem graph_tuples : GraphTuples M n W U ↔ Tuples M n W U := by
  constructor
  · rintro ⟨m,u,w⟩
    refine ⟨m,u,fun i hi s hs x hx => ?_⟩
    obtain ⟨t,ht,p,g⟩ := w i hi s hs x hx
    exact ⟨t,ht,(graph_off (m _ hs) (m _ ht)).mp p,map_at (m _ ht) g⟩
  · rintro ⟨m,u,w⟩
    refine ⟨m,u,fun i hi s hs x hx => ?_⟩
    obtain ⟨t,ht,p,rfl⟩ := w i hi s hs x hx
    exact ⟨t,ht,(graph_off (m _ hs) (m _ ht)).mpr p,((m _ ht).2 i hi).2⟩

theorem Bounded.tuples (M : ZFCModel.{0}) (n w u : Nat) :
    Bounded M (fun v => Tuples M (v n) (v w) (v u)) := by
  have g : Bounded M (fun v => GraphTuples M (v n) (v w) (v u)) := by
    unfold GraphTuples
    apply Bounded.both
    · apply Bounded.every
      apply Bounded.map
    apply Bounded.both
    · apply Bounded.nonempty
    apply Bounded.every
    apply Bounded.every
    apply Bounded.every
    apply Bounded.some
    apply Bounded.both
    · apply Bounded.off
    apply Bounded.edge
  exact g.congr fun _ => graph_tuples

theorem transfer_tuples (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mn : M.mem n X) (mw : M.mem W X) (mu : M.mem U X) (t : Tuples M n W U) :
    Tuples M (M.app j n) (M.app j W) (M.app j U) :=
  ((Bounded.tuples M 0 1 2).transfer6 e tx tn mn mw mu mu mu mu).mp t

end IU13B1.Large.Lift
