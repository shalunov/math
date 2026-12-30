import IU13BMountPolicyCodeAnswering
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

theorem relative_adm (M : ZFCModel.{0}) (φ : Formula) (n : Nat) (l : Nat → Nat)
    (small : ∀ i, l i < n) :
    Adm M (fun X v => sharpClassSat M.mem (fun z => M.mem z X) (v ∘ l) φ) := by
  induction φ generalizing n l with
  | eq i j => exact Emb.equal M (l i) (l j)
  | mem i j => exact Emb.member M (l i) (l j)
  | bot => exact (Emb.equal M 0 0).neg.congr fun _ _ => ⟨fun p => p rfl,False.elim⟩
  | imp _ _ ih ig => exact (ih n l small).imp (ig n l small)
  | all p ih =>
    have bound : ∀ i, push n l i < n+1 := by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (small i)
    apply ((ih (n+1) (push n l) bound).all n).congr
    intro X v
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    have eq : Function.update v n z ∘ push n l = push z (v ∘ l) := by
      funext i
      cases i with
      | zero => exact Function.update_self _ _ _
      | succ j => exact Function.update_of_ne (Nat.ne_of_lt (small j)) _ _
    rw [eq]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
