import IU13BLTrPairs

/-! Express maps and agreement off one coordinate without any assumption
about closure of the target under externally specified functions. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n W i s t : M.obj}

def GraphMap (M : ZFCModel.{0}) (s n W : M.obj) :=
  (∀ z, M.mem z s → ∃ a, M.mem a n ∧ ∃ x, M.mem x W ∧ z = M.ordered a x) ∧
  ∀ a, M.mem a n → ∃ x, M.mem x W ∧ M.atPair s a x ∧
    ∀ y, M.mem y W → M.atPair s a y → y = x

theorem graph_map : GraphMap M s n W ↔ M.Map s n W := by
  constructor
  · rintro ⟨shape,values⟩
    have step (a) (ma : M.mem a n) :
        M.mem (M.app s a) W ∧ M.atPair s a (M.app s a) ∧ ∀ y, M.atPair s a y → y = M.app s a := by
      obtain ⟨x,mx,e,u⟩ := values a ma
      have eq (y) (k : M.atPair s a y) : y = x := by
        obtain ⟨b,_,z,mz,p⟩ := shape _ k
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
        exact u _ mz k
      rw [M.laws.application _ _ _ e eq]
      exact ⟨mx,e,eq⟩
    refine ⟨?_,fun a ma => ⟨(step a ma).1,(step a ma).2.1⟩⟩
    intro z h
    obtain ⟨a,ma,x,_,rfl⟩ := shape _ h
    exact ⟨_,ma,congrArg (M.ordered a) ((step a ma).2.2 _ h)⟩
  · intro m
    constructor
    · intro z h
      obtain ⟨a,ma,rfl⟩ := m.1 z h
      exact ⟨_,ma,_,(m.2 _ ma).1,rfl⟩
    · intro a ma
      exact ⟨_,(m.2 _ ma).1,(m.2 _ ma).2,fun y _ k => (map_at m k).symm⟩

def GraphOff (M : ZFCModel.{0}) (n i s t : M.obj) :=
  ∀ k, M.mem k n → k ≠ i → ∃ x, M.atPair s k x ∧ M.atPair t k x

theorem graph_off (ms : M.Map s n W) (mt : M.Map t n W) :
    GraphOff M n i s t ↔ SameOff M n i s t := by
  constructor
  · intro h k m a
    obtain ⟨_,f,g⟩ := h k m a
    exact (map_at ms f).trans (map_at mt g).symm
  · intro h k m a
    refine ⟨_,(ms.2 k m).2,?_⟩
    rw [h _ m a]
    exact (mt.2 k m).2

namespace Bounded

theorem map (M : ZFCModel.{0}) (s n w : Nat) :
    Bounded M (fun v => M.Map (v s) (v n) (v w)) := by
  have g : Bounded M (fun v => GraphMap M (v s) (v n) (v w)) := by
    unfold GraphMap
    apply both
    · apply every
      apply some
      apply some
      apply ordered
    · apply every
      apply some
      apply both
      · apply edge
      apply every
      apply imp
      · apply edge
      apply eq
  exact g.congr fun _ => graph_map

theorem off (M : ZFCModel.{0}) (n i s t : Nat) :
    Bounded M (fun v => GraphOff M (v n) (v i) (v s) (v t)) := by
  unfold GraphOff
  apply every
  apply imp
  · apply neg
    apply eq
  apply valSome
  apply edge

theorem nonempty (M : ZFCModel.{0}) (u : Nat) :
    Bounded M (fun v => ∃ s, M.mem s (v u)) :=
  guarded (F := fun v s => M.mem s (v u)) (atom M 0 (u+1)) (fun _ t _ m => t _ (m u))

end Bounded
end IU13B1.Large.Lift
