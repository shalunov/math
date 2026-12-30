import SharpActualEMCrossMinimum
import SharpActualEMCrossSlide
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

variable {O' C' E' S' r : V.obj}

theorem SharpEMCrossMinimum.shift (mn : SharpEMCrossMinimum G A Y W T j n s p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A l Z O' C' E' S')
    (front : SharpEMFront V Y W i j n s t) (ab : sharpEMCrossPair V W K n s t a b)
    (ly : V.mem l Y) (il : i = l ∨ V.mem i l) (lj : V.mem l j) :
    ∃ u r, SharpEMFront V Y W l j n s u ∧
      (∀ h, V.mem h n → h ≠ V.empty → V.app u h = V.app t h) ∧
      sharpEMCrossPair V W Z n s u a r ∧
      ∀ c, V.mem c G.C → (V.atPair T c b ↔ V.atPair T c r) := by
  rcases il with rfl|il
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique f g
    exact ⟨_,_,front,fun _ _ _ => rfl,ab,fun _ _ => Iff.rfl⟩
  obtain ⟨u,r,up,down,ar,rb⟩ := sharp_actual_em_cross_slide q cut f g front ab ly il lj
  exact ⟨_,_,up,down.rest,ar,fun c cc =>
    (mn.earlier _ _ _ _ _ _ _ _ _ _ f down lj r b rb c cc).symm⟩

theorem SharpEMCrossMinimum.instances (mn : SharpEMCrossMinimum G A Y W T j n s p)
    (f : sharpEMCutFrame V A i K O C E S)
    (front : SharpEMFront V Y W i j n s t) (ab : sharpEMCrossPair V W K n s t a b)
    (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (xw : V.mem x W) (yw : V.mem y W) (xy : sharpEMCrossVaries V K n s t x y) :
    sharpEMInst V W T d a x ↔ sharpEMInst V W T d b y := by
  obtain ⟨u,um,au⟩ := sharp_assignment_push_exists xw ab.1
  obtain ⟨v,vm,bv⟩ := sharp_assignment_push_exists yw ab.2.1
  have eq := mn.before _ _ _ _ _ _ _ f front d u v dc (G.decrease _ _ mn.code dc (.inr (.inr pd)))
    (sharp_actual_em_cross_push ab xy um vm au bv)
  constructor
  · rintro ⟨r,rm,ar,sat⟩
    exact ⟨_,vm,bv,eq.mp (sharp_assignment_push_unique ab.1 rm um ar au ▸ sat)⟩
  rintro ⟨r,rm,br,sat⟩
  exact ⟨_,um,au,eq.mpr (sharp_assignment_push_unique ab.2.1 rm vm br bv ▸ sat)⟩

/-- Simultaneously for all intermediate first names. The body d and
the entire upper assignment a stay fixed. The later names, including
all nonstandard positions, are preserved. -/
def sharpEMCrossProfile (G : SharpEMDecoder V) (A Y W Q T i j n s t a b p d : V.obj) :=
  ∀ l, V.mem l Y → (i = l ∨ V.mem i l) → V.mem l j → ∀ Z O C E S,
    sharpEMCutFrame V A l Z O C E S →
    ∃ u r, SharpEMFront V Y W l j n s u ∧
      (∀ h, V.mem h n → h ≠ V.empty → V.app u h = V.app t h) ∧
      sharpEMCrossPair V W Z n s u a r ∧
      (∀ c, V.mem c G.C → (V.atPair T c b ↔ V.atPair T c r)) ∧
      (∀ x, V.mem x Z → sharpEMInst V W T d a x ∧ sharpEMInst V W T d r x) ∧
      (¬ V.atPair T p b → ∃ y, sharpEMLeastFailure V W Q T d r y ∧ ¬ V.mem y Z ∧
        ∀ h, V.mem h n → V.app u h ≠ y)

end IU13B2.Dyadic.InternalTree.Loom
