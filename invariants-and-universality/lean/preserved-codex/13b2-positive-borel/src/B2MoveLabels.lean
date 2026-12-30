import B2MoveSubstitution
import SharpMarkedNameInfinity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def properLabel (V : ZFCModel.{0}) (B C x u : V.obj) (checked : Bool) :=
  if checked then ∃ T, sharpLiteralConstructible V B T ∧ Labels V C T ∧ V.atPair T x u
  else u = x

def labelSlot (i : Nat) (checked : Bool) : Formula :=
  if checked then sharpFEx (sharpFAnd (sharpRename (push 3 (fun _ => 0)) sharpFLabels)
    (sharpBAtPair 0 (i+2) 1).compile)
  else .eq 0 (i+1)

theorem labelSlot.iff (i : Nat) (c : Bool) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (uc : sharpLiteralConstructible V B u) :
    sharpSat V B (push u s) (labelSlot i c) ↔ properLabel V B (s 1) (s i) u c := by
  cases c with
  | false => rfl
  | true =>
    change sharpSat V B (push u s) (sharpFEx _) ↔ ∃ T,
      sharpLiteralConstructible V B T ∧ Labels V (s 1) T ∧ V.atPair T (s i) u
    rw [sharp_sat_exist]
    apply exists_congr
    intro T
    apply and_congr_right
    intro tc
    have a := sharp_marked_push_in (sharp_marked_push_in sc uc) tc
    rw [sharp_sat_and]
    exact and_congr ((sharp_class_rename _ _ _ _ _).trans
      (sharp_sat_labels _ (fun _ => a _))) (sharp_sat_label_entry _ _ _ _ a)

theorem properLabel.exists (c : Bool)
    (pc : sharpLiteralConstructible V B M.carrier) (xc : sharpLiteralConstructible V B x) :
    ∃ u, sharpLiteralConstructible V B u ∧ properLabel V B M.carrier x u c := by
  cases c with
  | false => exact ⟨_,xc,rfl⟩
  | true =>
    obtain ⟨T,u,t,d,e⟩ := sharp_marked_original_table_total pc xc
    exact ⟨u,(sharp_marked_atPair_fields t e).2,T,t,d,e⟩

noncomputable def evaluateSlot (M : Presentation O) (g : Generic O S) (x : V.obj) (checked : Bool) :
    (extension M g).obj := if checked then check M g x else g.name x

theorem properLabel.val (g : Generic O S) {c : Bool}
    (w : properLabel V B M.carrier x u c) : g.name u = evaluateSlot M g x c := by
  cases c with
  | false => exact congrArg g.name (show u = x from w)
  | true =>
    obtain ⟨T,_,l,z⟩ := (show ∃ T, sharpLiteralConstructible V B T ∧ Labels V M.carrier T ∧
      V.atPair T x u from w)
    exact (check_eq M g ⟨T,l,z⟩).symm

end IU13B2.Dyadic.InternalTree.Loom
