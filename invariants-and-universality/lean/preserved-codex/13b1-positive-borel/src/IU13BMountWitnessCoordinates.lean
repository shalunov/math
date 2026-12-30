import IU13BMountWitnessBox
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

def Coordinates (H : Nat) (idx : Nat → Nat) := Scope.codesIn
  (fun N _ r => ∀ j, N.mem (r (idx j)) (r H))

theorem coords_push (H x : Nat) {v : Nat → Nat} (h : Coordinates H v) :
    Coordinates H (push x v) := by
  apply changeCode (ciAnd (ciMem x H) h)
  intro N L r
  constructor
  · rintro ⟨a,b⟩ (_|n)
    · exact a
    exact b n
  exact fun w => ⟨w 0,fun n => w (n+1)⟩

theorem coords_one (H x : Nat) : Coordinates H (fun _ => x) :=
  changeCode (ciMem x H) (fun _ _ _ => ⟨fun h _ => h,fun h => h 0⟩)

theorem localize (H : Nat) {v : Nat → Nat} (hh : Scope.codesIn (fun N _ r => N.isTrans (r H)))
    (hc : Coordinates H v)
    {P : (N : ZFCModel.{0}) → N.obj → (Nat → N.obj) → Prop}
    (cp : Scope.codesIn P) : Scope.codesIn (fun N _ r =>
      N.isTrans (r H) ∧ (∀ i, N.mem (r (v i)) (r H)) ∧ P N (r H) (fun i => r (v i))) := by
  obtain ⟨φ,h⟩ := cp
  refine changeCode (ciAnd hh (ciAnd hc (inner φ H v))) ?_
  intro N U r
  exact and_congr_right fun tr => and_congr_right fun small =>
    h N (r H) tr (fun i => r (v i)) small

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
