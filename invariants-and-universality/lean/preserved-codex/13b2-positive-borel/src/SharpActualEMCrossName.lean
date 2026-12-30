import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p : V.obj}

def sharpEMCrossUnique (V : ZFCModel.{0}) (U x : V.obj) (s : Nat → V.obj)
    (φ : Formula) : Prop :=
  ∀ z, V.mem z U → (sharpClassSat V.mem (fun t => V.mem t U) (push z s) φ ↔ z = x)

/-- One ordinary description, evaluated independently in each of the two
carriers. Its parameters may themselves vary along the old relation. -/
def sharpEMCrossName (V : ZFCModel.{0}) (U W R x y : V.obj) : Prop :=
  ∃ (φ : Formula) (i j k l i' j' k' l' : V.obj),
    (V.mem i U ∧ V.mem i' W ∧ V.atPair R i i') ∧
    (V.mem j U ∧ V.mem j' W ∧ V.atPair R j j') ∧
    (V.mem k U ∧ V.mem k' W ∧ V.atPair R k k') ∧
    (V.mem l U ∧ V.mem l' W ∧ V.atPair R l l') ∧
    sharpEMCrossUnique V U x (push i (push j (push k (V.env l)))) φ ∧
    sharpEMCrossUnique V W y (push i' (push j' (push k' (V.env l')))) φ

theorem sharp_actual_em_cross_slot (xu : V.mem x U) (yw : V.mem y W)
    (xy : V.atPair R x y) : sharpEMCrossName V U W R x y := by
  have h := And.intro xu (And.intro yw xy)
  exact ⟨.eq 0 1,x,x,x,x,y,y,y,y,h,h,h,h,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def sharpEMCrossAddr (V : ZFCModel.{0}) (t : Nat → V.obj) :=
  push V.empty (fun j => V.succ (t j))

theorem sharp_actual_em_cross_guard {φ : Formula} {s : Nat → V.obj}
    (name : sharpEMCrossUnique V U y s φ)
    {t : Nat → V.obj} (tw : ∀ j, V.mem (t j) V.omega)
    (am : V.Map a V.omega U) (data : ∀ j, V.app a (t j) = s j)
    (yu : V.mem y U) (S d : V.obj) :
    (∀ z, V.mem z U → ∀ b, V.Map b V.omega U → sharpAssignmentPush V a b z →
        sharpClassSat V.mem (fun r => V.mem r U) (fun j => V.app b (sharpEMCrossAddr V t j)) φ →
        sharpEMInst V U S d a z) ↔ sharpEMInst V U S d a y := by
  have test (z b) (zu : V.mem z U) (bm : V.Map b V.omega U) (pb : sharpAssignmentPush V a b z) :
      sharpClassSat V.mem (fun r => V.mem r U) (fun j => V.app b (sharpEMCrossAddr V t j)) φ ↔
        z = y := by
    have eq : (fun j => V.app b (sharpEMCrossAddr V t j)) = push z s := by
      funext j
      cases j with
      | zero => exact map_at bm pb.1
      | succ j => exact (map_at bm (pb.2 _ _ _ (tw j) rfl (am.2 _ (tw j)).2)).trans (data j)
    rw [eq]
    exact name _ zu
  constructor
  · intro all
    obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yu am
    exact all y yu b bm pb ((test _ _ yu bm pb).mpr rfl)
  · intro inst z zu b bm pb sat
    exact ((test _ _ zu bm pb).mp sat).symm ▸ inst

end IU13B2.Dyadic.InternalTree.Loom
