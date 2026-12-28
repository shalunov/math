import SharpMarkedPruneRename
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

def sharpBPruneRowName : SharpBoundedFormula :=
  .someMem 7 ((sharpBOrdered 0 2 1).and (sharpBOrdered 4 3 0))

def sharpBPruneFate : SharpBoundedFormula :=
  .someMem 2 (.someMem 6 (.someMem 7
    (sharpBPruneRowName.and
      ((sharpBPruneForward.rename (sharpPruneForwardSlots 2 1 0 5 6 4 7 8)).and
        (sharpBPruneForward.rename (sharpPruneForwardSlots 2 0 1 5 6 4 7 8))))))

def sharpPruneFrame (M : Presentation O) (C J U : V.obj) : Nat → V.obj :=
  push C (push M.carrier (push M.edges (push J (V.env U))))

theorem sharp_bprune_fate_sat (M : Presentation O) {C J U z : V.obj}
    (prod : V.Product U U J) (stock : sharpNameStock (O := O) U) :
    sharpBPruneFate.sat V (push z (sharpPruneFrame M C J U)) ↔
      ∃ p x y, V.mem p M.carrier ∧ V.mem x U ∧ V.mem y U ∧
        z = V.ordered p (V.ordered x y) ∧
        IU11121.Forcing.Forward O (Triples O C) p x y ∧
        IU11121.Forcing.Forward O (Triples O C) p y x := by
  let s := push z (sharpPruneFrame M C J U)
  change sharpBPruneFate.sat V s ↔ _
  have row (p x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) :
      sharpBPruneRowName.sat V (push y (push x (push p s))) ↔ z = V.ordered p (V.ordered x y) := by
    unfold sharpBPruneRowName
    rw [SharpBoundedFormula.sat_someMem]
    constructor
    · rintro ⟨j,_,h⟩
      rw [SharpBoundedFormula.sat_and,sharp_bordered_sat,sharp_bordered_sat] at h
      exact h.1 ▸ h.2
    · intro h
      refine ⟨_,(prod _).mpr ⟨_,_,xu,yu,rfl⟩,?_⟩
      rw [SharpBoundedFormula.sat_and,sharp_bordered_sat,sharp_bordered_sat]
      exact ⟨rfl,h⟩
  have both (p x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) :
      (sharpBPruneRowName.and ((sharpBPruneForward.rename (sharpPruneForwardSlots 2 1 0 5 6 4 7 8)).and
        (sharpBPruneForward.rename (sharpPruneForwardSlots 2 0 1 5 6 4 7 8)))).sat V (push y (push x (push p s))) ↔
        z = V.ordered p (V.ordered x y) ∧ IU11121.Forcing.Forward O (Triples O C) p x y ∧
        IU11121.Forcing.Forward O (Triples O C) p y x := by
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,row p x y xu yu,
      SharpBoundedFormula.rename_sat,SharpBoundedFormula.rename_sat,sharp_prune_slots_read,sharp_prune_slots_read]
    exact and_congr_right fun _ => and_congr
      (sharp_bprune_forward_sat M prod stock xu yu) (sharp_bprune_forward_sat M prod stock yu xu)
  unfold sharpBPruneFate
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨p,pp,h⟩
    obtain ⟨x,xu,g⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp h
    obtain ⟨y,yu,f⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp g
    exact ⟨p,x,y,pp,xu,yu,(both p x y xu yu).mp f⟩
  · rintro ⟨p,x,y,pp,xu,yu,eq,f,g⟩
    exact ⟨p,pp,(SharpBoundedFormula.sat_someMem _ _ _).mpr
      ⟨x,xu,(SharpBoundedFormula.sat_someMem _ _ _).mpr ⟨y,yu,(both p x y xu yu).mpr ⟨eq,f,g⟩⟩⟩⟩

theorem sharp_marked_prune_step (M : Presentation O) {B C J U : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (cc : sharpLiteralConstructible V B C) (jc : sharpLiteralConstructible V B J)
    (uc : sharpLiteralConstructible V B U) (pr : V.Product U U J) (stock : sharpNameStock (O := O) U) :
    ∃ D, sharpLiteralConstructible V B D ∧ ∀ z, V.mem z D ↔ V.mem z C ∧
      ∃ p x y, V.mem p M.carrier ∧ V.mem x U ∧ V.mem y U ∧
        z = V.ordered p (V.ordered x y) ∧
        IU11121.Forcing.Forward O (Triples O C) p x y ∧
        IU11121.Forcing.Forward O (Triples O C) p y x := by
  let s := sharpPruneFrame M C J U
  have frame (n : Nat) : sharpLiteralConstructible V B (s n) := by
    rcases n with _|_|_|_|n
    · exact cc
    · exact pc
    · exact lc
    · exact jc
    · exact uc
  obtain ⟨D,dc,rd⟩ := sharp_marked_separation V B C cc sharpBPruneFate.compile s (fun i _ => frame i)
  refine ⟨D,dc,fun z => (rd z).trans (and_congr_right fun zc => ?_)⟩
  exact (sharpBPruneFate.absolute _ (sharp_literal_constructible_transitive V B) _
    (fun n => by cases n with
      | zero => exact sharp_literal_constructible_transitive V B _ _ cc zc
      | succ n => exact frame n)).trans (sharp_bprune_fate_sat M pr stock)
end IU13B2.Dyadic.InternalTree.Loom
