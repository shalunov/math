import ClosedSequence1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t O H τ r : ZFSet.{u}} {P : Plain M a b c} {C : Comparison P O H}
  {A : Continuation C τ r}

def SigmaModel (N a b c : ZFSet.{u}) :=
  DisplayLow N a b c ∧ ∃ Y D, Pow N omega Y ∧ UniversalSquare N Y D ∧
    InternalFSigma N Y D ∧ SigmaCertificate N Y D ∧ AllFSigma D Y

def CohenModel (N a b c : ZFSet.{u}) :=
  AbstractOutcome N a b c ∧ NoBorelDecoder N

structure PrintedEndings (A : Continuation C τ r)  : Prop extends ThreeEndings A where
  sigmaModel : ∀ G, Generic A.full G → SigmaModel (extension A.full G) a b c
  cohenModel : ∀ I, Generic C.full I → CohenModel (extension C.full I) a b c

theorem ThreeEndings.printed (B : Ground M l) (v : Levels M l a b c t) (h : ThreeEndings A) :
    PrintedEndings A := by
  refine ⟨h,?_,?_⟩
  · intro G g
    have inc : M ⊆ extension A.full G := fun _ a => stock_in_extension A.full g B.axioms.basic a
    obtain ⟨m,Y,D,y,u,k,f⟩ := h.positive G g
    exact ⟨m,Y,D,y,u,internal_fsigma (generic_space B.axioms g) (inc B.nat) (inc B.bits) y k,k,f⟩
  intro I i
  have inc : M ⊆ extension C.full I := fun _ a => stock_in_extension C.full i B.axioms.basic a
  exact ⟨h.cohen I i,AbstractOutcome.no_borel B v (generic_space B.axioms i) inc (h.cohen I i)⟩

theorem uni_lmsw56_forcing (B : Ground M l) :
    ∃ a b c t, Levels M l a b c t ∧
      (∃ D : FirstStages M a c t, ∀ G, Generic D.full G → FirstOutcome D b G) ∧
      ∃ P : Plain M a b c, ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J ∧
        ∃ τ r, ∃ A : Continuation C τ r, PrintedEndings A := by
  obtain ⟨_,_,_,_,v,d,_,_,_,_,_,_,C,s,_,_,A,h⟩ := lmsw56_forcing B
  exact ⟨_,_,_,_,v,d,_,_,_,_,_,_,C,s,_,_,A,h.printed B v⟩

theorem uni_lmsw56 [Countable ↥M] (B : Ground M l) :
    ∃ a b c t, Levels M l a b c t ∧
      (∃ D : FirstStages M a c t, ∃ G, Generic D.full G ∧ FirstOutcome D b G ∧
        UniversalFour (extension D.full G) c) ∧
      ∃ P : Plain M a b c, ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J ∧
        ∃ τ r, ∃ A : Continuation C τ r, PrintedEndings A ∧
          ∃ G I K, Synchronized A G I K ∧
            GraphUniversal (extension C.graph (restrictFilter C.graph G)) b
              (val C.graph (restrictFilter C.graph G) C.host) ∧
            UniversalSquare (extension C.graph (restrictFilter C.graph G)) b
              (val C.graph (restrictFilter C.graph G) τ) ∧
            SigmaModel (extension A.full G) a b c ∧
            CohenModel (extension C.full I) a b c ∧
            PlainOutcome (extension P.full K) a b c := by
  obtain ⟨_,_,_,_,v,d,_,_,_,_,_,_,C,s,_,_,A,h,G,I,K,j,k,u,_,_,p⟩ := lmsw56 B
  have w := h.printed B v
  exact ⟨_,_,_,_,v,d,_,_,_,_,_,_,C,s,_,_,A,w,G,I,K,j,k,u,w.sigmaModel G j.positive,
    w.cohenModel I j.cohen,p⟩

end IU1634.Internal
