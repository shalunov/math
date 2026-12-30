import IU13BMountPolicyCodeRecordedWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

theorem inner (φ : Formula) (H : Nat) (l : Nat → Nat) :
    Scope.codesIn (fun N _ r => sharpClassSat N.mem (fun x => N.mem x (r H)) (fun i => r (l i)) φ) := by
  induction φ generalizing H l with
  | eq i j => exact ciEq (l i) (l j)
  | mem i j => exact ciMem (l i) (l j)
  | imp a b ia ib => exact ciImp (ia H l) (ib H l)
  | bot => exact ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
  | all a ih =>
    let up : Nat → Nat := fun
      | 0 => 0
      | i+1 => l i + 1
    apply changeCode (ciBall H (ih (H+1) up))
    intro N U r
    change (∀ x, N.mem x (r H) → sharpClassSat N.mem (fun x => N.mem x (r H))
      (fun i => push x r (up i)) a) ↔
      (∀ x, N.mem x (r H) → sharpClassSat N.mem (fun x => N.mem x (r H))
      (push x (fun i => r (l i))) a)
    apply forall_congr'
    intro x
    have eq : (fun i => push x r (up i)) = push x (fun i => r (l i)) := by
      funext i
      cases i <;> rfl
    rw [eq]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
