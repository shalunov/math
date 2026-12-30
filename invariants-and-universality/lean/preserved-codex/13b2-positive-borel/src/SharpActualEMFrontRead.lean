import SharpActualEMFrontTrial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V}

/-- If a membership guard can fail on a tuple with no later
positions, the failure is on the larger name and bounds all word
points below it. -/
theorem sharp_actual_em_front_guard_last {y : V.obj}
    (last : ∀ h, V.mem h n → h = V.empty)
    (guard : sharpEMGuarded G d)
    (cases :
      ((SharpEMTupleFailure G A W i n s t E T p d a b y ∧
        sharpEMLeastFailure V W Q T d b y ∧
        (sharpEMGuarded G d → V.Ordinal y ∧ sharpEMLaterGuard V n s t b y)) ∨
       (SharpEMTupleFailure G A W i n t s E T p d b a y ∧
        sharpEMLeastFailure V W Q T d a y ∧
        (∀ l, V.mem l Y → V.mem l j → ¬ V.mem y l) ∧
        (sharpEMGuarded G d → V.Ordinal y ∧ (sharpEMLaterGuard V n s t a y ∨ V.mem y j))))) :
    V.atPair T p b ∧ ¬ V.atPair T p a ∧ V.Ordinal y ∧ V.mem y j ∧
      ∀ l, V.mem l Y → V.mem l j → ¬ V.mem y l := by
  have none (x) (later : sharpEMLaterGuard V n s t x y) : False := by
    obtain ⟨_,h,_,hn,ne,_⟩ := later
    exact ne (last h hn)
  rcases cases with ⟨_,_,low⟩|⟨bad,_,small,hi⟩
  · exact (none b (low guard).2).elim
  exact ⟨bad.yes,bad.no,(hi guard).1,(hi guard).2.resolve_left (none a),small⟩

end IU13B2.Dyadic.InternalTree.Loom
