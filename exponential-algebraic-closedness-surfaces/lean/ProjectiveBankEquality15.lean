module
public import ProjectiveGaussScaled15
@[expose] public section
noncomputable section
open Set Algebra Matrix Polynomial
namespace EAC.ResultI.Pivot15.Gauss
variable {F:Type} [CommRing F] [Algebra ℂ F] {n:ℕ}
def linearRows (U:Matrix (Fin n) (Fin n) ℤ) (x:Fin n→F):Fin n→F:=U.map (Int.castRingHom F) *ᵥ x
theorem linear_inverse (U H:Matrix (Fin n) (Fin n) ℤ) (inv:H*U=1) (x:Fin n→F):
    linearRows H (linearRows U x)=x:=by
  unfold linearRows;rw [Matrix.mulVec_mulVec]
  let f:Matrix (Fin n) (Fin n) ℤ→+*Matrix (Fin n) (Fin n) F:=(Int.castRingHom F).mapMatrix
  change (f H * f U)*ᵥx=x
  rw [←map_mul,inv,map_one,one_mulVec]
def enlarged (t:F) (x:Fin n→F) (U:Matrix (Fin n) (Fin n) ℤ) (S:Set (Fin n)) (k l:ℕ) : Subalgebra ℂ F:=
  Algebra.adjoin ℂ ({t} ∪ range (fun j=>t^l*x j) ∪ (fun i=>t^k*linearRows U x i) '' S)
def adapted (t:F) (x:Fin n→F) (U:Matrix (Fin n) (Fin n) ℤ) (S:Set (Fin n)) (k l:ℕ) : Subalgebra ℂ F:=by
  classical exact Algebra.adjoin ℂ ({t}∪range (fun j=>t^(if j∈S then k else l)*linearRows U x j))

/-- Keeping all fast original coordinates neither enlarges nor shrinks the
physical scaled chart ring: the slow generators are already supplied, and
all fast versions of them are recovered by multiplying by a power of t.
No division by t takes place; the equality holds over t=0 as well. -/
theorem banks_eq (t:F) (x:Fin n→F) (U H:Matrix (Fin n) (Fin n) ℤ) (inv:H*U=1)
    (S:Set (Fin n)) {k l:ℕ} (kl:k≤l):enlarged t x U S k l=adapted t x U S k l:=by
  classical
  let B:=enlarged t x U S k l;let C:=adapted t x U S k l
  have tb:t∈B:=Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  have tc:t∈C:=Algebra.subset_adjoin (Or.inl rfl)
  have fast (i):t^l*x i∈B:=Algebra.subset_adjoin (Or.inl (Or.inr ⟨i,rfl⟩))
  have slow (i) (hi:i∈S):t^k*linearRows U x i∈B:=Algebra.subset_adjoin (Or.inr ⟨i,hi,rfl⟩)
  have marked (i):t^(if i∈S then k else l)*linearRows U x i∈C:=Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
  have all (i):t^l*linearRows U x i∈C:=by
    by_cases hi:i∈S
    · have small:t^k*linearRows U x i∈C:=by simpa [hi] using marked i
      have e:l=l-k+k:=by omega
      have good:=C.mul_mem (C.pow_mem tc (l-k)) small
      rwa [←mul_assoc,←pow_add,←e] at good
    simpa [hi] using marked i
  have lin (T:Subalgebra ℂ F) (P:Matrix (Fin n) (Fin n) ℤ) (w:Fin n→F) (z:F)
      (inT:∀i,z*w i∈T) (j):z*linearRows P w j∈T:=by
    change z*(∑i,(P j i:F)*w i)∈T
    rw [Finset.mul_sum]
    apply T.sum_mem;intro i _
    rw [mul_left_comm];exact T.mul_mem (T.intCast_mem _) (inT i)
  apply le_antisymm
  · apply Algebra.adjoin_le;intro y hy;rcases hy with ((rfl|⟨i,rfl⟩)|⟨i,hi,rfl⟩)
    · exact tc
    · change t^l*x i ∈ C
      have hx:=lin C H (linearRows U x) (t^l) all i
      rwa [linear_inverse U H inv x] at hx
    · simpa [hi] using marked i
  · apply Algebra.adjoin_le;intro y hy;rcases hy with (rfl|⟨i,rfl⟩)
    · exact tb
    by_cases hi:i∈S
    · simpa [hi] using slow i hi
    simpa [hi] using lin B U x (t^l) fast i
end EAC.ResultI.Pivot15.Gauss
end
