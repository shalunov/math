import IU13BMountWitnessStatement
import IU13BMountWitnessCoordinates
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
theorem coord_cons {N : ZFCModel.{0}} {r : Nat → N.obj} {j x : Nat} {v : Nat → Nat} :
    (∀ i, N.mem (r (push x v i)) (r j)) ↔ N.mem (r x) (r j) ∧ ∀ i, N.mem (r (v i)) (r j) := by
  constructor
  · exact fun h => ⟨h 0,fun i => h (i+1)⟩
  rintro ⟨a,b⟩ (_|n)
  · exact a
  exact b n

theorem inside_code (H Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S t Vt C B : Nat) :
    Scope.codesIn (fun N _ r => Inside N (r H) (r Low) (r Small) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r δ) (r Raw) (r F) (r EncName) (r q) (r e) (r S) (r t) (r Vt) (r C) (r B)) := by
  have pc := coords_push H Low (coords_push H Small (coords_push H Ω (coords_push H Zero (coords_push H One (coords_push H Two (coords_push H Three (coords_push H Four (coords_push H Five (coords_push H Six (coords_push H Seven (coords_push H Par (coords_push H Var (coords_push H namedδ (coords_push H δ (coords_push H Raw (coords_push H F (coords_push H EncName (coords_push H q (coords_push H e (coords_push H S (coords_push H t (coords_push H Vt (coords_push H C (coords_one H B))))))))))))))))))))))))
  refine changeCode (localize H (trans_code H) pc (RankedRows_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24)) ?_
  intro N U r
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [coord_cons, forall_const]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
