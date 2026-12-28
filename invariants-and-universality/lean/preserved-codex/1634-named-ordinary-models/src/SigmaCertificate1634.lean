import PanelWide1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N Y W D A V x y n : ZFSet.{u}}

/-- One internal code for all tests. A triple of natural numbers selects the
    slice of the first input, the stage output bit and the closed summand.
    The remaining test excludes an internally listed family of finite cylinders. -/
def SigmaCertificate (N Y D : ZFSet.{u}) :=
  ∃ W ∈ N, ∃ V ∈ N, W ⊆ Events N ∧ Injects (prod grid omega) omega V ∧
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ u, pair (pair x y) u ∈ D → ∀ n ∈ omega,
    n ∈ u ↔ ∃ i ∈ omega, ∃ j ∈ omega, ∃ k ∈ omega,
      ClosedPiece N omega digits ∅ one W j k (SliceCode V x (pair n i)) y

def CodedSigmaOutcome (N a b c : ZFSet.{u}) :=
  DisplayLow N a b c ∧ ∃ Y D, Pow N omega Y ∧ UniversalSquare N Y D ∧
    SigmaCertificate N Y D ∧ AllFSigma D Y

theorem CodedSigmaOutcome.ordinary {a b c} (h : CodedSigmaOutcome N a b c) :
    SigmaOutcome N a b c := by
  obtain ⟨m,_,_,y,d,_,f⟩ := h
  exact ⟨m,_,_,y,d,f⟩

theorem events_lift (h : M ⊆ N) : Events M ⊆ Events N := by
  intro t m
  obtain ⟨i,l,q,k,rfl⟩ := mem_prod.mp m
  obtain ⟨j,u,e,z,rfl⟩ := mem_prod.mp k
  obtain ⟨w,a,b,t,f,r,g⟩ := fin_mem.mp z
  exact pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨u,fin_mem.mpr ⟨w,h a,_,t,_,h r,g⟩⟩⟩

theorem certify_bundle (U : Space N) (wm : omega ∈ N) (m : W ∈ N) (sub : W ⊆ Events N)
    (vm : V ∈ N) (w : Injects (prod grid omega) omega V) (h : StageFunction N W Y A)
    (l : BundleLaw Y V (StageAccept Y A) D) : SigmaCertificate N Y D ∧ AllFSigma D Y := by
  have sigma := stage_sigma h.2.2.1 (tests_fsigma h sub)
  refine ⟨⟨_,m,_,vm,sub,w,?_⟩,bundle_fsigma U wm h.1 vm w sigma l⟩
  intro x a y b u z n i
  rw [l.2 _ a _ b _ z _ i]
  have e {j} (k : j ∈ omega) := stage_eq h
    (slice_in U wm h.1 vm (pair_mem_prod.mpr ⟨i,k⟩) ⟨x,a⟩) b
  exact ⟨fun ⟨_,k,t⟩ => ⟨_,k,(e k).mp t⟩,fun ⟨_,k,t⟩ => ⟨_,k,(e k).mpr t⟩⟩

end IU1634.Internal
