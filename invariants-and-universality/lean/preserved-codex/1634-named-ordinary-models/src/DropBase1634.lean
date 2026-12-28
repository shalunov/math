import RecordFilter1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {I X A Y : ZFSet.{u}}
def DropBase (M y z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ x ∈ M, y = pair i x ∧ ∃ q ∈ M, ∃ d ∈ M, x = pair q d ∧ z = pair i d

include B in
theorem drop_small (im : I ∈ M) (am : A ∈ M) (y : AtMost M omega Y) :
    ∃ S ∈ M, S ⊆ prod I A ∧ Below M S omega ∧
      ∀ i ∈ I, ∀ d ∈ A, pair i d ∈ S ↔ ∃ q ∈ M, pair i (pair q d) ∈ Y := by
  have ym := y.1
  let S := relation I A (fun i d => ∃ q ∈ M, ∃ x ∈ M, x = pair q d ∧ pair i x ∈ Y)
  have sm : S ∈ M := B.rel im am (by internal_def)
  let F := relation Y S (DropBase M)
  have fm : F ∈ M := B.rel ym sm (by unfold DropBase; internal_def)
  refine ⟨S,sm,fun _ t => (mem_sep.mp t).1,B.image_bound B.omega_square ym sm fm y.2 ?_ ?_,?_⟩
  · intro x u v r t
    obtain ⟨_,_,_,_,_,_,rfl,_,_,_,_,rfl,rfl⟩ := rel_mem.mp r
    obtain ⟨_,_,_,_,_,_,e,_,_,_,_,b,rfl⟩ := rel_mem.mp t
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact pair_inj.mpr ⟨rfl,(pair_inj.mp b).2⟩
  · intro z t
    obtain ⟨i,j,d,l,rfl⟩ := mem_prod.mp (mem_sep.mp t).1
    obtain ⟨_,_,q,m,_,n,rfl,b⟩ := rel_mem.mp t
    exact ⟨_,b,rel_mem.mpr ⟨b,t,i,B.transitive im j,_,n,rfl,q,m,d,B.transitive am l,rfl,rfl⟩⟩
  intro i j d l
  constructor
  · intro e
    obtain ⟨_,_,q,m,_,_,rfl,b⟩ := rel_mem.mp e
    exact ⟨q,m,b⟩
  rintro ⟨q,m,b⟩
  exact rel_mem.mpr ⟨j,l,q,m,_,B.space.pairing m (B.transitive am l),rfl,b⟩

end IU1634.Internal
