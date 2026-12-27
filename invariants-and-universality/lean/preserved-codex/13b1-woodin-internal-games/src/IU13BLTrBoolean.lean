import IU13BLTrTuples

/-! Boolean table rules at the transported tuple set. Conjunction
uses both weaker conditions in the actual definition. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {X N j R U A B D : M.obj}

namespace Bounded

theorem table (r u : Nat) {F : (Nat → M.obj) → M.obj → M.obj → Prop}
    (h : Bounded M (fun s => F (fun a => s (a+2)) (s 1) (s 0))) :
    Bounded M (fun s => ∀ p t, M.atPair (s r) p p → M.mem t (s u) → F s p t) := by
  have g : Bounded M (fun s => ∀ p, M.atPair (s r) p p →
      ∀ t, M.mem t (s u) → F s p t) := by
    apply diagAll
    apply every
    exact h
  exact g.congr fun _ => ⟨fun w p s k l => w p k s l,fun w p k s l => w p s k l⟩

theorem negTable (M : ZFCModel.{0}) :
    Bounded M (fun v => NegTable M (v 0) (v 1) (v 2) (v 3)) := by
  unfold NegTable
  apply table
  apply iff
  · apply edge
  apply keyAll
  apply neg
  apply edge

theorem weaker (M : ZFCModel.{0}) (r a b p t : Nat) :
    Bounded M (fun v => ∃ q z, M.atPair (v r) (v p) q ∧ M.atPair (v r) (v p) z ∧
      M.atPair (v a) q (v t) ∧ M.atPair (v b) z (v t)) := by
  have g : Bounded M (fun v => ∃ q, M.atPair (v r) (v p) q ∧
      ∃ z, M.atPair (v r) (v p) z ∧ M.atPair (v a) q (v t) ∧ M.atPair (v b) z (v t)) := by
    apply valSome
    apply valSome
    apply both <;> apply edge
  exact g.congr fun _ => ⟨fun ⟨q,l,z,k⟩ => ⟨q,z,l,k⟩,fun ⟨q,z,l,k⟩ => ⟨q,l,z,k⟩⟩

theorem andTable (M : ZFCModel.{0}) :
    Bounded M (fun v => AndTable M (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold AndTable
  apply table
  apply iff
  · apply edge
  apply weaker

end Bounded

theorem transfer_neg (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mr : M.mem R X) (mu : M.mem U X) (ma : M.mem A X) (mb : M.mem B X)
    (h : NegTable M R U A B) :
    NegTable M (M.app j R) (M.app j U) (M.app j A) (M.app j B) :=
  ((Bounded.negTable M).transfer6 e tx tn mr mu ma mb mb mb).mp h

theorem transfer_and (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mr : M.mem R X) (mu : M.mem U X) (ma : M.mem A X) (mb : M.mem B X) (md : M.mem D X)
    (h : AndTable M R U A B D) :
    AndTable M (M.app j R) (M.app j U) (M.app j A) (M.app j B) (M.app j D) :=
  ((Bounded.andTable M).transfer6 e tx tn mr mu ma mb md md).mp h

end IU13B1.Large.Lift
