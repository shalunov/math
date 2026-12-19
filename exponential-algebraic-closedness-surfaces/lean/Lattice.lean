module
public import Descent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
open Set Matrix Module
namespace EAC.ResultI
variable {n k r : ℕ} {A : Rows k n}

theorem split_range (A : Rows k n) :
    ∃ r, ∃ (D : Rows k r) (S : Rows r n), A = D*S ∧ Sat S ∧ Function.Injective D.mulVec := by
  let f := A.mulVecLin
  let L := LinearMap.range f
  let r := finrank ℤ L
  let b : L ≃ₗ[ℤ] (Fin r → ℤ) := (Module.finBasis ℤ L).equivFun
  let g := L.subtype.comp b.symm.toLinearMap
  let h := b.toLinearMap.comp f.rangeRestrict
  refine ⟨r,LinearMap.toMatrix' g,LinearMap.toMatrix' h,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change f x = (b.symm (b (f.rangeRestrict x))).val
    rw [b.symm_apply_apply]
    rfl
  · apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    intro y
    obtain ⟨x,hx⟩ := (b.symm y).property
    have hx' : f.rangeRestrict x = b.symm y := Subtype.ext hx
    refine ⟨x,?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change b (f.rangeRestrict x) = y
    rw [hx',b.apply_symm_apply]
  · intro x y hxy
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at hxy
    exact b.symm.injective (Subtype.ext hxy)

theorem complex_surj (ha : Indep A) :
    Function.Surjective ((A.map (Int.castRingHom ℂ))).mulVecLin := by
  intro x
  obtain ⟨y,hy⟩ := ha x
  exact ⟨y,hy⟩

theorem saturate_rows (ha : Indep A) :
    ∃ S : Rows k n, Sat S ∧ ∃ (U : Rows k k) (m : ℕ), 0 < m ∧ U*A = (m : ℤ) • S := by
  obtain ⟨r,D,S,he,hs,hinj⟩ := split_range A
  have hd : Indep D := by
    intro x
    obtain ⟨y,hy⟩ := ha x
    rw [he,add_comp] at hy
    exact ⟨_,hy⟩
  have eq : r = k := by
    have hl := LinearMap.finrank_le_finrank_of_injective (f := D.mulVecLin) hinj
    have hr := LinearMap.finrank_le_finrank_of_surjective (complex_surj hd)
    simp at hl hr
    exact le_antisymm hl hr
  subst r
  have hdet : D.det ≠ 0 := by
    have hu : IsUnit ((Int.castRingHom ℂ).mapMatrix D) :=
      Matrix.mulVec_surjective_iff_isUnit.mp (complex_surj hd)
    have hh := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [← RingHom.map_det] at hh
    exact fun hz => hh.ne_zero (by rw [hz,map_zero])
  have hU : D.adjugate * A = D.det • S := by
    rw [he, ← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨S,hs,?_⟩
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨-D.adjugate,(-D.det).toNat,by omega,?_⟩
    rw [Matrix.neg_mul,hU,Int.toNat_of_nonneg (by omega),neg_smul]
  · exact ⟨D.adjugate,D.det.toNat,by omega,by rw [Int.toNat_of_nonneg h.le,hU]⟩
end EAC.ResultI
end
noncomputable section
open Set Cardinal
namespace EAC.ResultI
variable {n k r : ℕ} {V : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K}

def block (A : Rows k n) (p : Point n) := coords (pairMap A p)
theorem block_poly (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n)
    {f : (Coord k → ℂ) → ℂ} (h : Poly f) :
    q (fun p => f (block A p)) ∈ Algebra.adjoin ℂ (ran q (block A)) := by
  let L := Algebra.adjoin ℂ (ran q (block A))
  induction h with
  | c a =>
    rw [show (fun _ : Point n => a) = algebraMap ℂ (Point n → ℂ) a from rfl,q.commutes]
    exact L.algebraMap_mem _
  | x i => exact Algebra.subset_adjoin ⟨i,rfl⟩
  | @add f g _ _ h1 h2 =>
    change q ((fun p => f (block A p)) + (fun p => g (block A p))) ∈ L
    rw [map_add]
    exact L.add_mem h1 h2
  | @mul f g _ _ h1 h2 =>
    change q ((fun p => f (block A p)) * (fun p => g (block A p))) ∈ L
    rw [map_mul]
    exact L.mul_mem h1 h2

theorem block_comp (hc : ClosedG V) (hq : Generic V q) (A : Rows k n) (B : Rows r k)
    (i : Coord r) : IsAlgebraic (Algebra.adjoin ℂ (ran q (block A)))
      (q (fun p => block (B*A) p i)) := by
  let L := Algebra.adjoin ℂ (ran q (block A))
  obtain ⟨f,g,hf,hg,h⟩ := clear_pair B (Poly.x i)
  let F := fun p => f (block A p)
  let G := fun p => g (block A p)
  let u := fun p => block (B*A) p i
  have hn : q G ≠ 0 := by
    intro he
    obtain ⟨p,hp⟩ := (show V.Nonempty from by
      by_contra hne
      exact one_ne_zero ((map_one q).symm.trans (hq.1 1 (fun p hp => (hne ⟨p,hp⟩).elim))))
    exact (h (pairMap A p) (mon_torus A (hc.1 p hp))).1 (q_project hc hq A hg he p hp)
  have eq : q G * q u = q F := by
    rw [← map_mul]
    apply q_zero hq
    intro p hp
    change g (coords (pairMap A p)) * coords (pairMap (B*A) p) i = f (coords (pairMap A p))
    rw [mul_comm,pair_comp B A (hc.1 p hp)]
    exact (h (pairMap A p) (mon_torus A (hc.1 p hp))).2
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn)
    (isAlgebraic_algebraMap (⟨q G,block_poly q A hg⟩ : L)) ?_
  rw [eq]
  exact isAlgebraic_algebraMap (⟨q F,block_poly q A hf⟩ : L)

theorem block_span (hc : ClosedG V) (hq : Generic V q) (A S : Rows k n)
    (U : Rows k k) (m : ℕ) (hm : 0 < m) (he : U*A = (m : ℤ) • S) :
    ran q (block S) ⊆ (geom K).closure (ran q (block A)) := by
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  rintro _ ⟨i,rfl⟩
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  have ha := block_comp hc hq A U i
  rw [he] at ha
  cases i with
  | inl i =>
    have e : (fun p => block ((m : ℤ) • S) p (.inl i)) =
        (algebraMap ℂ (Point n → ℂ) (m : ℂ)) * fun p => block S p (.inl i) := by
      funext p
      change lin (((m : ℤ) • S) i) p.1 = (m : ℂ) * lin (S i) p.1
      simp [lin,Matrix.smul_apply,Finset.mul_sum,mul_assoc]
    rw [e,map_mul,q.commutes] at ha
    let L := Algebra.adjoin ℂ (ran q (block A))
    have hn : algebraMap ℂ K (m : ℂ) ≠ 0 :=
      (map_ne_zero (algebraMap ℂ K)).mpr (by exact_mod_cast hm.ne')
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn)
      (isAlgebraic_algebraMap (algebraMap ℂ L (m : ℂ))) ha
  | inr i =>
    have e : (fun p => block ((m : ℤ) • S) p (.inr i)) =
        (fun p => block S p (.inr i)) ^ m := by
      funext p
      change chi (((m : ℤ) • S) i) p.2 = chi (S i) p.2 ^ m
      unfold chi
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      change p.2 j ^ ((m : ℤ) * S i j) = _
      rw [mul_comm,zpow_mul,zpow_natCast]
    rw [e,map_pow] at ha
    exact IsAlgebraic.of_pow hm ha

theorem saturation : Saturation := by
  intro n V s h
  unfold Strict at h
  have hf := (not_and.mp h) s.1.2.2.2
  push Not at hf
  obtain ⟨k,hk,hkn,A,hi,hA⟩ := hf
  obtain ⟨S,hs,U,m,hm,he⟩ := saturate_rows hi
  have hiS : Indep S := by
    obtain ⟨B,hB⟩ := hs
    exact fun x => ⟨addMap B x,by rw [← add_comp,hB,EAC.add_one]⟩
  refine ⟨k,S,hk,hkn,hiS,hs,fun hS => ?_⟩
  apply with_generic s.1.2.1
  intro K _ _ _ q hq
  have hl := rank_low (F := block S) s.1.1 hq (fun i => clear_pair S (Poly.x i)) hS
  apply hA
  exact rank_high hq (hl.trans (((geom K).cRk_mono (block_span s.1.1 hq A S U m hm he)).trans
    ((geom K).cRk_closure _).le))
end EAC.ResultI
end
