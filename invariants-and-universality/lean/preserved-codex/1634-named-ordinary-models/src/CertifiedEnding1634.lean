import SigmaCertificate1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {τ : ZFSet.{u}}
include B v s in
theorem coded_ending (A : Continuation C τ r) {G : Set A.full.Conditions}
    (g : Generic A.full G) (sm : τ ∈ M) (sn : HereditaryName C.graph τ)
    (k : Roster M b (records M b) r)
    (h : UniversalSquare (extension C.graph (restrictFilter C.graph G)) b
      (val C.graph (restrictFilter C.graph G) τ)) :
    CodedSigmaOutcome (extension A.full G) a b c := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension A.full g B.axioms.basic
  have down : LowerSigns P.locked c b O H := s.down B v
  have chain := graph_chain B v s
  have n := horizontal_second B v s (graph_horizontal B v s) (A.above.generic B.space g)
  have ar := positive_arithmetic B v C down A g n chain
  have d := pair_law B A.pair A.above (stage_closed B v C down) g
  obtain ⟨_,J,jm,p⟩ := transfer_guests B d g (v.steps B).2.2 k (continuation_size B v C A) h
  have wm := reads_mem A.full (G := G) A.tests
  obtain ⟨Y,Z,m⟩ := form_function u (inc B.nat) (inc B.bits) wm
  obtain ⟨_,y,L,lm,l,e⟩ := A.reals.2.2.1 g
  obtain rfl := pow_unique m.1 y
  have code : ReadsTable Y b (val C.graph (restrictFilter C.graph G) τ) L (StageAccept Y Z)
      (Accepted (records M b) r (RealizedRecord C.graph G)) := by
    refine ⟨l.1,?_⟩
    intro x i y j f w a b
    have t := (pair_mem_prod.mp (l.1.1 a)).2
    have z := (pair_mem_prod.mp (l.1.1 b)).2
    exact (stage_eq m t z).trans (continuation_trace B v A g sm sn k (pair_mem_prod.mpr ⟨i,j⟩)
      ((e _ i _ t).mp a) ((e _ j _ z).mp b))
  obtain ⟨V,vm,f⟩ := stream_code B
  obtain ⟨D,dm,z⟩ := bundle_decoder u (inc B.nat) m.1 (inc vm) (stage_accept u (inc B.nat) m.1 m.2.1)
  have i : M ⊆ extension A.full G := fun _ a => inc a
  exact ⟨ar,_,_,m.1,universal_bundle u (inc v.second.1) (inc B.nat) m.1 ar.2.2.2.1
    (inc vm) f jm p lm code dm z,certify_bundle u (inc B.nat) wm
      (fun t a => events_lift i ((A.tests.2.2 g t).mp a).1) (inc vm) f m z⟩

include B v s in
theorem actual_graph {G : Set C.graph.Conditions} (g : Generic C.graph G) :
    NoCollapse C.graph G b ∧ GraphUniversal (extension C.graph G) b (val C.graph G C.host) :=
  ⟨horizontal_second B v s (graph_horizontal B v s) g,
    universal_from_horizontal B v s (graph_horizontal B v s) (graph_chain B v s) g⟩

end IU1634.Internal
