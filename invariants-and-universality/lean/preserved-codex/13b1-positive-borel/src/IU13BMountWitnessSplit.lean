import IU13BMountWitnessSpelling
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

def Split (N : ZFCModel.{0}) (z : N.obj) (P : N.obj → N.obj → Prop) :=
  ∃ x y, z = N.ordered x y ∧ P x y

theorem split_iff {P : M.obj → M.obj → Prop} :
    Split M (M.ordered x y) P ↔ P x y := by
  constructor
  · rintro ⟨s,t,e,p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact p
  exact fun p => ⟨x,y,rfl,p⟩

theorem split_code (z : Nat) {Q : (N : ZFCModel.{0}) → N.obj → (Nat → N.obj) → Prop} (c : Scope.codesIn Q) :
    Scope.codesIn (fun N U r => Split N (r z) (fun x y => Q N U (push y (push x r)))) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered (z+2) 1 0) c)))
  intro N U tr r incl
  constructor
  · rintro ⟨x,_,y,_,e,p⟩
    exact ⟨x,y,e,p⟩
  rintro ⟨x,y,e,p⟩
  have h := ordered_parts tr (show N.mem (N.ordered x y) U from e ▸ incl z)
  exact ⟨x,h.1,y,h.2,e,p⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
