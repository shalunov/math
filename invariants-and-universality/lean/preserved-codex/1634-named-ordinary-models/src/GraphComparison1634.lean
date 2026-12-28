import GraphUniform1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t O H : ZFSet.{u}} {P : Plain M a b c}

theorem shared_comparison (B : Ground M l) (v : Levels M l a b c t)
    (C : Comparison P O H) (s : LowerSigns P.locked c b O H) (k : Chain C.graph b)
    (h : ∀ G, Generic C.graph G → NoCollapse C.graph G b ∧
      GraphUniversal (extension C.graph G) b (val C.graph G C.host)) :
    (∀ G, Generic P.full G →
      DisplayLow (extension P.full G) a b c ∧ NoBinaryHost (extension P.full G) b a ∧
      ¬ ∃ D, RealSquare (extension P.full G) D) ∧
    (∀ G, Generic C.full G → AbstractOutcome (extension C.full G) a b c) ∧
    ∃ τ ∈ M, HereditaryName C.graph τ ∧
      (∀ G, Generic C.graph G → UniversalSquare (extension C.graph G) b (val C.graph G τ)) ∧
      ∃ r, Roster M b (records M b) r ∧ ∃ A : Continuation C τ r,
        ∀ G, Generic A.full G → SigmaOutcome (extension A.full G) a b c := by
  obtain ⟨τ,m,n,w⟩ := graph_uniform B v (stage_closed B v C s) C.middle.1.1 C.middle.1.2.1
  have u := fun G g => w G g (h G g).1 (h G g).2
  obtain ⟨f,y⟩ := graph_endings B v C s m n k (fun G g => (h G g).1) u
  exact ⟨fun _ g => plain_outcome B v P g,f,_,m,n,u,y⟩

end IU1634.Internal
