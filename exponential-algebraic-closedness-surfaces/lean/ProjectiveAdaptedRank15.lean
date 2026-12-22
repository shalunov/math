module
public import ProjectivePhysicalRestriction15
@[expose] public section
noncomputable section
open Set Algebra Cardinal IsLocalRing
namespace EAC.ResultI.Pivot15.Gauss
open Return14 Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D] {n m:ℕ}
private theorem map_rows {R L:Type} [CommRing R] [CommRing L] [Algebra ℂ R] [Algebra ℂ L] (f:R→ₐ[ℂ]L) (U:Rows n n) (x:Fin n→R) (i:Fin n):
    f (linearRows U x i)=linearRows U (f∘x) i:=by change f (∑j,(U i j:R)*x j)=∑j,(U i j:L)*f (x j);simp
private theorem rows_scale {R:Type} [CommRing R] [Algebra ℂ R] (u:R) (U:Rows n n) (x:Fin n→R) (i:Fin n):
    linearRows U (fun j=>u*x j) i=u*linearRows U x i:=by
  change (∑j,(U i j:R)*(u*x j))=u*∑j,(U i j:R)*x j
  simp only [Finset.mul_sum,mul_left_comm]

theorem fast_marked_zero (U:Rows n n) (mark:Fin m→Fin n) (k l:ℕ) (kl:k<l) (π:D) (irr:Irreducible π)
    (c:Fin n→D) (d:Fin m→D) (x:Fin n→FractionRing D)
    (fast:∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D _ π)^l*x i)
    (slow:∀j,algebraMap D (FractionRing D) (d j)=(algebraMap D _ π)^k*linearRows U x (mark j)):
    ∀j,linearRows U (fun i=>coeffMap D (residue D (c i))*fibreVar D^l) (mark j)=0:=by
  let f:=IsScalarTower.toAlgHom ℂ D (FractionRing D)
  let ρ:D→ₐ[ℂ](cut D).ResidueField:=⟨(coeffMap D).comp (residue D),tower_base⟩
  have pc:ρ π=0:=by change coeffMap D (residue D π)=0; rw [(residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr irr.not_isUnit),map_zero]
  have ce:f∘c=fun i=>(f π)^l*x i:=funext fast
  intro j
  have eq:linearRows U c (mark j)=π^(l-k)*d j:=by
    apply IsFractionRing.injective D (FractionRing D)
    change f (linearRows U c (mark j))=f (π^(l-k)*d j)
    rw [map_rows,ce,rows_scale,map_mul,map_pow,show f (d j)=(f π)^k*linearRows U x (mark j) from slow j,←mul_assoc,←pow_add,show l-k+k=l by omega]
  have val:linearRows U (ρ∘c) (mark j)=0:=by
    rw [←map_rows,eq,map_mul,map_pow,pc,zero_pow (by omega : l-k≠0),zero_mul]
  change linearRows U (fun i=>ρ (c i)*fibreVar D^l) (mark j)=0
  simp_rw [mul_comm (ρ _)]
  rw [rows_scale];change fibreVar D^l*linearRows U (ρ∘c) (mark j)=0;rw [val,mul_zero]

/-- The actual unmarked linear rows alone recover the two independent
leading coordinates. The marked fast orders really vanish at t=0. -/
theorem rank_unmarked {L:Type} [Field L] [Algebra ℂ L] (U H:Rows n n) (inv:H*U=1)
    (mark:Fin m→Fin n) (p:Fin n→L) (zero:∀j,linearRows U p (mark j)=0) (a b:Fin n)
    (ind:AlgebraicIndependent ℂ (![p a,p b]:Fin 2→L)):
    2≤trdeg ℂ (adjoin ℂ ((linearRows U p) '' (range mark)ᶜ)):=by
  classical
  let B:=adjoin ℂ ((linearRows U p) '' (range mark)ᶜ)
  have rows (j):linearRows U p j∈B:=by
    by_cases hj:j∈range mark
    · obtain ⟨k,rfl⟩:=hj;rw [zero];exact B.zero_mem
    exact Algebra.subset_adjoin ⟨j,hj,rfl⟩
  have mem (i):p i∈B:=by
    rw [←congrFun (linear_inverse U H inv p) i]
    change ∑j,(H i j:L)*linearRows U p j∈B
    exact B.sum_mem (fun j _=>B.mul_mem (B.intCast_mem _) (rows j))
  let x:Fin 2→B:=![⟨p a,mem a⟩,⟨p b,mem b⟩]
  have comp:B.val∘x=![p a,p b]:=by funext i;fin_cases i <;>rfl
  have hi:AlgebraicIndependent ℂ x:=AlgebraicIndependent.of_comp B.val (comp ▸ ind)
  simpa using hi.cardinalMk_le_trdeg
end EAC.ResultI.Pivot15.Gauss
end
