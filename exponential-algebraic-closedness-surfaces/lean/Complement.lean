module
public import Lattice
@[expose] public section
noncomputable section
open Set Matrix Module Cardinal
namespace EAC.ResultI
variable {n k r : ℕ} {A : Rows k n}

theorem complement (hs : Sat A) :
    ∃ r, k + r = n ∧ ∃ (B : Rows n k) (D : Rows n r) (C : Rows r n),
      B*A + D*C = 1 := by
  obtain ⟨B,hB⟩ := hs
  let f := A.mulVecLin
  let L := LinearMap.ker f
  let r := finrank ℤ L
  let b : L ≃ₗ[ℤ] (Fin r → ℤ) := (Module.finBasis ℤ L).equivFun
  let g := (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) - B.mulVecLin.comp f
  have hg : ∀ x, g x ∈ L := by
    intro x
    change f (x - B.mulVecLin (f x)) = 0
    rw [map_sub]
    have h : f.comp B.mulVecLin = LinearMap.id := by
      rw [show f = A.mulVecLin from rfl,← Matrix.mulVecLin_mul,hB,Matrix.mulVecLin_one]
    rw [← LinearMap.comp_apply,h,LinearMap.id_apply,sub_self]
  have surj : Function.Surjective f := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B,hB⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at hr
  refine ⟨r,hr,B,LinearMap.toMatrix' (L.subtype.comp b.symm.toLinearMap),
    LinearMap.toMatrix' (b.toLinearMap.comp (g.codRestrict L hg)),?_⟩
  apply Matrix.toLin'.injective
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  apply LinearMap.ext
  intro x
  change B.mulVecLin (f x) + (b.symm (b (⟨g x,hg x⟩ : L))).val = x
  rw [b.symm_apply_apply]
  exact add_sub_cancel _ _

def enlarged (V : Set (Point n)) (A : Rows k n) : Set (Point n) :=
  {p | Torus p.2 ∧ ∃ p₀ ∈ V, joint A p₀ = joint A p}

theorem included {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) :
    V ⊆ enlarged V A := fun p hp => ⟨hc.1 p hp,p,hp,rfl⟩

theorem mon_plus (A B : Rows k n) {y : Vec n} (hy : Torus y) :
    monMap (A+B) y = monMap A y * monMap B y := by
  funext i
  simp only [monMap,chi,Matrix.add_apply,Pi.mul_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (hy j) _ _)

variable {V : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem mon_alg (hq : Generic V q) {S : Set K} (A : Rows k n) (B : Rows r k)
    (hy : ∀ p ∈ V, Torus p.2) (hs : mySet q A ⊆ S) (i : Fin r) :
    IsAlgebraic (Algebra.adjoin ℂ S) (q (fun p => monMap (B*A) p.2 i)) := by
  let L := Algebra.adjoin ℂ S
  let f := fun j (p : Point n) => monMap A p.2 j
  let P := fun a : Row k => ∏ j, (f j) ^ (a j).toNat
  have hp : ∀ a, q (P a) ∈ L := by
    intro a
    unfold P
    rw [map_prod]
    apply L.prod_mem
    intro j _
    rw [map_pow]
    exact L.pow_mem (Algebra.subset_adjoin (hs ⟨j,rfl⟩)) _
  have hv : ∀ a (p : Point n), P a p = part a (fun _ => monMap A p.2) 0 := by
    intro a p
    simp only [P,Finset.prod_apply,Pi.pow_apply,part,f]
  have hn : ∀ a p, p ∈ V → P a p ≠ 0 := by
    intro a p h
    rw [hv]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (mon_torus A (hy p h) j)
  have hne : q (P (-B i)) ≠ 0 := by
    intro hz
    have hh := q_zero hq (f := P (-B i) * (P (-B i))⁻¹) (g := 1)
      (fun p h => mul_inv_cancel₀ (hn _ _ h))
    rw [map_mul,map_one,hz,zero_mul] at hh
    exact zero_ne_one hh
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne)
    (isAlgebraic_algebraMap (⟨_,hp (-B i)⟩ : L)) ?_
  rw [← map_mul]
  have e : q (P (-B i) * (fun p => monMap (B*A) p.2 i)) = q (P (B i)) := by
    apply q_zero hq
    intro p h
    rw [Pi.mul_apply,mon_comp B A (hy p h),mul_comm]
    apply (eq_div_iff (hn _ _ h)).mp
    rw [hv,hv]
    exact chi_parts (B i) (fun _ => monMap A p.2) 0 (mon_torus A (hy p h))
  rw [e]
  exact isAlgebraic_algebraMap (⟨_,hp (B i)⟩ : L)

theorem enlarged_rank {A : Rows k n} (hf : Full V A)
    (hq : Generic (enlarged V A) q) :
    (geom K).cRk (ran q coords) ≤ n := by
  let M := geom K
  obtain ⟨r,hr,B,D,C,he⟩ := complement hf.1.2.2.2.1
  let S := ran q (joint A) ∪ mySet q C
  have hk : M.cRk (ran q (joint A)) ≤ k := by
    apply rank_bound hq
    rintro ⟨u,hu⟩
    apply hf.2
    refine ⟨u,fun f h hz => hu f h fun p hp => ?_⟩
    obtain ⟨_,p₀,hp₀,e⟩ := hp
    change f (fun i => joint A p (u i)) = 0
    rw [← e]
    exact hz p₀ hp₀
  have hC : M.cRk (mySet q C) ≤ r :=
    (M.cRk_le_cardinalMk _).trans (mk_range_le.trans (mk_fin _).le)
  have hs : M.cRk S ≤ n := by
    have hh := M.cRk_inter_add_cRk_union_le (ran q (joint A)) (mySet q C)
    exact (le_add_self.trans hh).trans ((add_le_add hk hC).trans (by rw [← Nat.cast_add,hr]))
  suffices h : ran q coords ⊆ M.closure S from
    (M.cRk_mono h).trans ((M.cRk_closure _).le.trans hs)
  have ht : ∀ p ∈ enlarged V A, Torus p.2 := fun _ h => h.1
  rintro _ ⟨(i|i),rfl⟩
  · exact M.subset_closure S (by simp [M,geom]) (Or.inl ⟨.inl i,rfl⟩)
  · have hA : mySet q A ⊆ S := by
      unfold S
      rw [ran_joint]
      exact subset_union_right.trans subset_union_left
    have e : q (fun p => coords p (.inr i)) =
        q (fun p => monMap (B*A) p.2 i) * q (fun p => monMap (D*C) p.2 i) := by
      rw [← map_mul]
      apply q_zero hq
      intro p hp
      exact (congrFun (show p.2 = monMap (B*A) p.2 * monMap (D*C) p.2 by
        rw [← mon_plus _ _ (ht p hp),he,mon_one]) i)
    rw [show M = geom K from rfl,geom,AlgebraicIndependent.matroid_closure_eq]
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    change IsAlgebraic _ (q (fun p => coords p (.inr i)))
    rw [e]
    exact (mon_alg hq A B ht hA i).mul (mon_alg hq C D ht subset_union_right i)
end EAC.ResultI
end
