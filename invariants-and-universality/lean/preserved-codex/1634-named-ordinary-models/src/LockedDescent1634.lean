import BlockFusion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t Z : ZFSet.{u}} {P : InternalForcing M}

def OmegaFusion (P : InternalForcing M) :=
  ∀ Z ∈ M, ∀ s : Descent P Z, ∃ p : P.Conditions, ∀ n, P.le p (s.term n)

include B in
theorem descent_range (m : Z ∈ M) (s : Descent P Z) :
    ∃ I, DirectedIn P I ∧ Below M I omega ∧ ∀ n, (s.term n).val ∈ I := by
  let I := ZFSet.sep (fun p => ∃ i ∈ M, pair i p ∈ Z) P.carrier
  have im : I ∈ M := B.sep P.carrier_mem (by internal_def)
  have all (n) : (s.term n).val ∈ I := mem_sep.mpr
    ⟨(s.term n).property,_,B.transitive B.nat (number_mem n),s.at_term n⟩
  have term {p} (u : p ∈ I) : ∃ n, p = (s.term n).val := by
    obtain ⟨_,i,_,e⟩ := mem_sep.mp u
    obtain ⟨n,rfl⟩ := numbered (pair_mem_prod.mp (s.1.1 e)).1
    exact ⟨n,func_single s.1 e (s.at_term n)⟩
  refine ⟨I,⟨im,fun _ e => (mem_sep.mp e).1,?_⟩,
    B.reverse im B.nat m ?_ (fun _ _ _ => func_single s.1)
      B.natInfinite.1.1 B.nat (B.idBound B.nat),all⟩
  · intro p i q j
    obtain ⟨n,rfl⟩ := term i
    obtain ⟨k,rfl⟩ := term j
    exact ⟨_,all (max n k),s.le (le_max_left n k),s.le (le_max_right n k)⟩
  intro p i
  obtain ⟨n,rfl⟩ := term i
  exact ⟨_,number_mem n,s.at_term n⟩

include B in
theorem locked_fusion (v : Levels M l a b c t) (h : IsLocked M c b a P) :
    OmegaFusion P := by
  intro Z m s
  obtain ⟨I,i,k,q⟩ := descent_range B m s
  have u := v.steps B
  have r := (u.2.2.square B).rank v.third.1 (B.idBound v.third.1)
  obtain ⟨p,j⟩ := block_fusion B u.1 u.2.1 r h i k
  exact ⟨p,fun n => j _ (q n)⟩

end IU1634.Internal
