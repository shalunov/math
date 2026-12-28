import UniversalBundle1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H τ r F : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) (C : Comparison P O H) (s : LowerSigns P.locked c b O H)

def HasSigmaSquare (N : ZFSet.{u}) :=
  ∃ Y D, Pow N omega Y ∧ UniversalSquare N Y D ∧ AllFSigma D Y

include B v C s in
theorem continuation_universal (A : Continuation C τ r) {G : Set A.full.Conditions}
    (g : Generic A.full G) (sm : τ ∈ M) (sn : HereditaryName C.graph τ)
    (k : Roster M b (records M b) r)
    (h : UniversalSquare (extension C.graph (restrictFilter C.graph G)) b
      (val C.graph (restrictFilter C.graph G) τ)) :
    HasSigmaSquare (extension A.full G) := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension A.full g B.axioms.basic
  have d := pair_law B A.pair A.above (stage_closed B v C s) g
  obtain ⟨_,J,jm,p⟩ := transfer_guests B d g (v.steps B).2.2 k (continuation_size B v C A) h
  obtain ⟨Y,y,L,lm,T,tm,h',f⟩ := continuation_test B v A g sm sn k
  obtain ⟨W,m,w⟩ := stream_code B
  obtain ⟨D,dm,x⟩ := bundle_decoder u (inc B.nat) y (inc m) tm
  exact ⟨_,_,y,universal_bundle u (inc v.second.1) (inc B.nat) y
    (continuation_continuum B v C s A g) (inc m) w jm p lm h' dm x,
    bundle_fsigma u (inc B.nat) y (inc m) w f x⟩

include B v C s in
theorem comparison_universal {G : Set C.full.Conditions} (g : Generic C.full G)
    (h : UniversalSquare (extension C.graph (restrictFilter C.graph G)) b F) :
    ∃ D, RealSquare (extension C.full G) D := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension C.full g B.axioms.basic
  have d := cohen_law B C.ending P.reals (stage_closed B v C s) g
  have z := (v.steps B).2.1
  obtain ⟨r,k⟩ := roster_exists B (z.square B) ⟨P.add.carrier_mem,z.cohen_size B P.reals⟩
  obtain ⟨fm,J,jm,p⟩ := transfer_guests B d g (v.steps B).2.2 k (comparison_size B v C) h
  obtain ⟨Y,y,L,lm,T,tm,h'⟩ := cohen_test B v C g k fm
  obtain ⟨W,m,w⟩ := stream_code B
  obtain ⟨D,dm,x⟩ := bundle_decoder u (inc B.nat) y (inc m) tm
  exact ⟨D,Y,y,universal_bundle u (inc v.second.1) (inc B.nat) y
    (comparison_first B v C s g).2 (inc m) w jm p lm h' dm x⟩

def SigmaOutcome (N a b c : ZFSet.{u}) := DisplayLow N a b c ∧ HasSigmaSquare N

def AbstractOutcome (N a b c : ZFSet.{u}) :=
  DisplayLow N a b c ∧ (∃ D, RealSquare N D) ∧
    ¬ ∃ Y F, Pow N omega Y ∧ UniversalSquare N Y F ∧ BorelSquare N Y F

include B v C s in
theorem graph_endings (sm : τ ∈ M) (sn : HereditaryName C.graph τ)
    (k : Chain C.graph b) (n : ∀ G, Generic C.graph G → NoCollapse C.graph G b)
    (h : ∀ G, Generic C.graph G → UniversalSquare (extension C.graph G) b (val C.graph G τ)) :
    (∀ G, Generic C.full G → AbstractOutcome (extension C.full G) a b c) ∧
    ∃ r, Roster M b (records M b) r ∧ ∃ A : Continuation C τ r,
      ∀ G, Generic A.full G → SigmaOutcome (extension A.full G) a b c := by
  constructor
  · intro G g
    have j := C.ending.above.generic B.space g
    have e := cohen_arithmetic B v C s g (n _ j) k
    exact ⟨e.1,comparison_universal B v C s g (h _ j),e.2⟩
  obtain ⟨r,y,⟨A⟩⟩ := winning_roster B v C sm sn
  refine ⟨r,y,A,?_⟩
  intro G g
  have j := A.above.generic B.space g
  exact ⟨positive_arithmetic B v C s A g (n _ j) k,continuation_universal B v C s A g sm sn y (h _ j)⟩

end IU1634.Internal
