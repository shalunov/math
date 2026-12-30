import B2ColumnInclusion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open GuardedCode
variable {G : SharpEMDecoder V} {i j n m e r z E : V.obj}
variable {p q : V.obj → V.obj → V.obj → Prop}

theorem columnBounds_iff (tr : V.isTrans U) (au : V.mem A U) (h : V.Map a V.omega U) :
    columnSubset V A U a ∧ columnSuperset V A U a ↔ V.app a V.empty = A := by
  have w := V.laws.infinity.1.1
  have read (x b) (bm : V.Map b V.omega U) (pb : sharpAssignmentPush V a b x) :
      (columnMarked V A U b ↔ V.mem x A) ∧
      (columnArgument V A U b ↔ V.mem x (V.app a V.empty)) := by
    unfold columnMarked columnArgument
    rw [map_at bm pb.1,map_at bm (pb.2 _ _ _ w rfl (h.2 _ w).2)]
    exact ⟨Iff.rfl,Iff.rfl⟩
  constructor
  · rintro ⟨l,u⟩
    apply V.laws.ext
    intro x
    constructor
    · intro xa
      have xu := tr _ (h.2 _ w).1 _ xa
      obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists xu h
      exact (read x b bm pb).1.mp (u x xu b bm pb ((read x b bm pb).2.mpr xa))
    · intro xa
      have xu := tr _ au _ xa
      obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists xu h
      exact (read x b bm pb).2.mp (l x xu b bm pb ((read x b bm pb).1.mpr xa))
  intro e
  constructor
  · intro x _ b bm pb m
    exact (read x b bm pb).2.mpr (e.symm ▸ (read x b bm pb).1.mp m)
  intro x _ b bm pb m
  exact (read x b bm pb).1.mpr (e ▸ (read x b bm pb).2.mp m)

end IU13B2.Dyadic.InternalTree.Loom
