import B2ColumnBind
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

def columnSlot (V : ZFCModel.{0}) (l : Nat → Prop) [DecidablePred l] (j : Nat) :=
  if l j then V.empty else V.succ (sharpTag V j)

theorem columnSlot.bound (V : ZFCModel.{0}) (l : Nat → Prop) [DecidablePred l] (j : Nat) :
    V.mem (columnSlot V l j) V.omega := by
  unfold columnSlot
  split
  · exact V.laws.infinity.1.1
  exact V.laws.infinity.1.2 _ (emCompiler_sharp_tag_natural _ _)

theorem columnSlot.read {C S : V.obj} (fr : sharpEMTicketFrame V A U C E S)
    (tr : V.isTrans U) (au : V.mem A U) (l : Nat → Prop) [DecidablePred l] (φ : Formula) :
    ∃ (c : V.obj) (k : Nat), V.mem c C ∧ ∀ a, V.Map a V.omega U →
      ∀ s : Nat → V.obj, (∀ j < k, if l j then A = s j else sharpExternalEnv V a j = s j) →
        (V.atPair S c a ↔ sharpClassSat V.mem (fun z => V.mem z U) s φ) := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨c,cc,sem⟩ := columnRead.bind G φ (columnSlot V l) (columnSlot.bound _ _)
  obtain ⟨k,h⟩ := sharp_actual_em_formula_slots V φ
  refine ⟨c,k,by rw [sharp_actual_em_internal_frame_codes G fr]; exact cc,?_⟩
  intro a am s slot
  rw [sem fr tr au am]
  have value (b) (bm : V.Map b V.omega U) (pb : sharpAssignmentPush V a b A) :
      sharpClassSat V.mem (fun z => V.mem z U) (fun j => V.app b (columnSlot V l j)) φ ↔
      sharpClassSat V.mem (fun z => V.mem z U) s φ := by
    apply h
    intro j w
    have z := slot _ w
    unfold columnSlot
    split
    · rw [ite_eq_left ‹l j›] at z
      exact (map_at bm pb.1).trans z
    rw [ite_eq_right ‹¬ l j›] at z
    have m := emCompiler_sharp_tag_natural V j
    exact (map_at bm (pb.2 _ _ _ m rfl (am.2 _ m).2)).trans z
  constructor
  · intro read
    obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists au am
    exact (value b bm pb).mp (read b bm pb)
  exact fun sat b bm pb => (value b bm pb).mpr sat

end IU13B2.Dyadic.InternalTree.Loom
