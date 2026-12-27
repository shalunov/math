import IU885Slices
import IU885Section
import IU885Project

/-! Cofinal stability for §8.8.5. Every witness is in the given model.
We only need a single good vertical section at each starting base. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {D Q F b r s z q H : M}

def StableAt (F x : M) := ∃ d q, DegreeOf x d ∧ edge F d q ∧ Slice F x q

theorem cofinal_stability (g : MapOn F D Q)
    (u : UniformSlices F H) (hb : Tape b) :
    ∃ r x, Tape r ∧ Interleave b r x ∧ Computes x b ∧ StableAt F x := by
  obtain ⟨q,v⟩ := u.1.2.1 _ (power_spec.mpr hb)
  have h := ((u.2 _ _).mp v).2
  obtain ⟨r,t,k,w⟩ := section_meets _ h
  obtain ⟨x,d,a,l,e⟩ := k
  obtain ⟨q',v'⟩ := u.1.2.1 _ (power_spec.mpr a.1)
  have h' := ((u.2 _ _).mp v').2
  obtain ⟨y,z,_,m,j,i⟩ := w _ h'
  obtain ⟨Y,_,p,n,o⟩ := i
  obtain ⟨X,t'⟩ := interleave_exists x y
  have k' := assoc_degree a j p t' n
  have eq := atJoin_unique g (show AtJoin F x y q from ⟨X,_,t',k',o⟩) m
  exact ⟨r,x,t,a,first_projection a,d,q,l,e,eq.symm ▸ h'⟩

theorem receiver_8_8_5 (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q : M, Degrees D ∧ Classes Q ∧ ∀ F, MapOn F D Q →
      ∃ H, UniformSlices F H ∧
        ∀ b, Tape b → ∃ r x, Tape r ∧ Interleave b r x ∧ Computes x b ∧ StableAt F x := by
  obtain ⟨D,Q,s,c⟩ := carriers M
  refine ⟨D,Q,s,c,fun F g => ?_⟩
  obtain ⟨H,u⟩ := slices ad s c g
  exact ⟨H,u,fun _ h => cofinal_stability g u h⟩

end InvariantsUniversality.Internal884.Q885
