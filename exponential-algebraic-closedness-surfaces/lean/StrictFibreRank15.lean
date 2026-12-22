module
public import StrictGenericIndependent15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {B S:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] [Algebra B S] [IsScalarTower ℂ B S] {n d:ℕ}

theorem pure_geometric_rank {X:Set (Vec n)} (mem:X.Nonempty) (pureX:PureFibre X d) :
    AtLeast X id d ∧ ¬AtLeast X id (d+1) := by
  obtain ⟨k,Z,rfl,irr⟩:=pureX
  obtain ⟨x,hx⟩:=mem;obtain ⟨j,mj⟩:=mem_iUnion.mp hx
  obtain ⟨s,dom⟩:=(irr j).2.1
  exact ⟨⟨s,fun f h van=>dom f h (fun x h=>van x (mem_iUnion.mpr ⟨j,h⟩))⟩,dim_iUnion Z (fun i=>(irr i).2.2)⟩

theorem generic_coordinate_rank (z:Fin n→S) (k:ℕ):
    ∃h:B,h≠0 ∧∀τ:B→ₐ[ℂ]ℂ,τ h≠0 → (AtLeast (relativeImage τ z) id k ↔
      ∃s:Fin k↪Fin n,AlgebraicIndependent B (fun i=>z (s i))) := by
  choose w nz eq using fun s:Fin k↪Fin n=>generic_projected_dominance (B:=B) z s
  refine ⟨∏s,w s,Finset.prod_ne_zero_iff.mpr (fun i _=>nz i),fun τ live=>?_⟩
  rw [map_prod] at live
  exact exists_congr (fun s=>eq s τ (Finset.prod_ne_zero_iff.mp live s (Finset.mem_univ _)))

theorem geometric_rank_formula [FaithfulSMul B S] (z:Fin n→S) (gen:adjoin B (range z)=⊤) (h:B) (nh:h≠0)
    (pure_open:∀τ:B→ₐ[ℂ]ℂ,τ h≠0 → (relativeImage τ z).Nonempty ∧ PureFibre (relativeImage τ z) d) :
    trdeg ℂ S=trdeg ℂ B+d := by
  obtain ⟨h₁,n₁,lower⟩:=generic_coordinate_rank (B:=B) z d
  obtain ⟨h₂,n₂,upper⟩:=generic_coordinate_rank (B:=B) z (d+1)
  obtain ⟨τ,all⟩:=affine_nonzero_place B (h*h₁*h₂) (mul_ne_zero (mul_ne_zero nh n₁) n₂)
  rw [map_mul,map_mul] at all
  have pp:=pure_open τ (left_ne_zero_of_mul (left_ne_zero_of_mul all))
  obtain ⟨low,up⟩:=pure_geometric_rank pp.1 pp.2
  obtain ⟨s,is⟩:=(lower τ (right_ne_zero_of_mul (left_ne_zero_of_mul all))).mp low
  have top:=mt (upper τ (right_ne_zero_of_mul all)).mpr up
  rw [←trdeg_add_eq ℂ B (A:=S)]
  apply congrArg (trdeg ℂ B+·)
  apply le_antisymm
  · let A:=adjoin B (range z)
    letI : Algebra.IsAlgebraic A S:=⟨fun x=>isAlgebraic_algebraMap (⟨x,show x∈adjoin B (range z) from gen ▸ trivial⟩:A)⟩
    obtain ⟨F,sub,bas⟩:=exists_isTranscendenceBasis_subset (R:=B) (range z)
    by_contra! bigger
    have ct:#(Fin (d+1))≤#F:=by rw [mk_fin,bas.cardinalMk_eq_trdeg,Nat.cast_add,Nat.cast_one];exact natCast_add_one_le_iff.mpr bigger
    obtain ⟨v⟩:=(Cardinal.le_def _ _).mp ct
    choose j hit using fun i:Fin (d+1)=>sub (v i).property
    let t:Fin (d+1)↪Fin n:=⟨j,fun i k e=>v.injective (Subtype.ext ((hit i).symm.trans (e ▸ hit k)))⟩
    apply top; refine ⟨t,?_⟩
    change AlgebraicIndependent B (fun i=>z (j i))
    simp_rw [hit];exact bas.1.comp v v.injective
  · simpa only [mk_fin] using is.cardinalMk_le_trdeg
end EAC.ResultI.Return14
end
