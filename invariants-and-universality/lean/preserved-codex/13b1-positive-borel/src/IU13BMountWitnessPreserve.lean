import IU13BMountWitnessRelativize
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

variable {X P : M.obj}
open IU13B2.Dyadic.InternalTree
theorem transport_local
    {J : (N : ZFCModel.{0}) → N.obj → (Nat → N.obj) → Prop} (code : Scope.codesIn J)
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (k : Nat) (v : Nat → M.obj) (cx : M.mem c X) (vx : ∀ i, i < k → M.mem (v i) X) :
    J M X (Loom.paramValue M k v c) ↔
    J M P (Loom.paramValue M k (fun i => M.app f (v i)) (M.app f c)) := by
  obtain ⟨φ,rep⟩ := code
  let l := fun i : Nat => if i < k then i else k
  have bound : ∀ i, l i < k + 1 := by
    intro i
    unfold l
    split <;> omega
  have adj (u : Nat → M.obj) (z : M.obj) :
      Loom.paramValue M k u z ∘ l = Loom.paramValue M k u z := by
    funext i
    by_cases h : i < k <;> simp [l,Loom.paramValue,h]
  have first i : M.mem (Loom.paramValue M k v c i) X := by
    unfold Loom.paramValue
    split
    · exact vx _ (by assumption)
    exact cx
  have last i : M.mem (Loom.paramValue M k (fun i => M.app f (v i)) (M.app f c) i) P := by
    unfold Loom.paramValue
    split
    · exact (el.1.2 _ (vx _ (by assumption))).1
    exact (el.1.2 _ cx).1
  have law := Loom.elementary_transfer_parameters el (relative_adm M φ (k+1) l bound) k v cx vx
  rw [adj,adj] at law
  exact (rep M X tx _ first).symm.trans (law.trans (rep M P tp _ last))

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
