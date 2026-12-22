module
public import StrictTropLex14

@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]

/-- Laurent characters lie in the algebraic span of the original toric
coordinates at the generic point. Clear negative exponents on the actual
torus; the generic hom is not assumed to preserve pointwise inversion. -/
theorem character_closure (hc : ClosedG W) (hn : W.Nonempty)
    {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic W q) (a : Row n) :
    values q (character a) ∈ (geom K).closure (ran q Prod.snd) := by
  classical
  let S := Algebra.adjoin ℂ (ran q Prod.snd)
  let f (i : Fin n) (p : Point n) := p.2 i
  let B (b : Row n) : Point n → ℂ := ∏ i, (f i)^(b i).toNat
  have Bval (b : Row n) (p : Point n) : B b p = ∏ i, p.2 i^(b i).toNat := by
    simp [B,f,Finset.prod_apply,Pi.pow_apply]
  have Bmem (b : Row n) : q (B b) ∈ S := by
    dsimp only [B]
    rw [map_prod]
    exact S.prod_mem (fun i _ => by
      rw [map_pow]
      exact S.pow_mem (Algebra.subset_adjoin (show q (f i) ∈ ran q Prod.snd from ⟨i,rfl⟩)) _)
  have nz (b : Row n) : q (B b) ≠ 0 := by
    dsimp only [B]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [map_pow]
    apply pow_ne_zero
    intro hz
    obtain ⟨p,hp⟩ := hn
    exact hc.1 p hp i (hq.2 _ (Poly.x (Sum.inr i : Coord n)) hz p hp)
  have eq := q_zero hq (f := (fun p => chi a p.2) * B (-a)) (g := B a) (by
    intro p hp
    have h := chi_parts a (fun _ => p.2) 0 (hc.1 p hp)
    have hz : (∏ i, p.2 i ^ ((-a) i).toNat) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hc.1 p hp i))
    change chi a p.2 * B (-a) p = B a p
    rw [Bval,Bval]
    exact (eq_div_iff hz).mp h)
  rw [map_mul] at eq
  have heq : values q (character a) = q (B a) / q (B (-a)) := (eq_div_iff (nz _)).mpr eq
  rw [geom,AlgebraicIndependent.matroid_closure_eq,heq]
  apply (Subalgebra.mem_algebraicClosure S K).mpr
  rw [div_eq_mul_inv]
  exact (isAlgebraic_algebraMap (A := K) (⟨_,Bmem a⟩ : S)).mul
    (isAlgebraic_algebraMap (A := K) (⟨_,Bmem (-a)⟩ : S)).inv

/-- Extract a bivariate polynomial for any chosen character and any single
toric coordinate of a curve. Its full nonzero support, not a chosen initial
binomial, may be used in the two-scale test. -/
theorem character_equation (hc : ClosedG W) (hir : Irred W) (hd : ¬AtLeast W Prod.snd 2)
    (a : Row n) (j : Fin n) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ p ∈ W, eval ![chi a p.2,p.2 j] P = 0 := by
  classical
  apply with_generic hir
  intro L _ _ _ q hq
  let F (p : Point n) : Vec 2 := ![chi a p.2, p.2 j]
  have hc' : ran q F ⊆ (geom L).closure (ran q Prod.snd) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact character_closure hc hir.1 hq a
    · exact (geom L).subset_closure _ (by simp [geom]) ⟨j,rfl⟩
  have rk := ((geom L).cRk_mono hc').trans (((geom L).cRk_closure _).le.trans
    (rank_bound (d := 1) hq hd))
  have h : ¬ Dominant W F := by
    intro d
    have atL : AtLeast W F 2 := ⟨Function.Embedding.refl _,d⟩
    have reg (i : Fin 2) : RegularFn (fun p => F p i) := by
      fin_cases i
      · exact signal_regular (character a)
      · exact signal_regular (raw (.inr j))
    have hl := rank_low hc hq reg atL
    have eq : (2:Cardinal) ≤ 1 := hl.trans rk
    norm_num at eq
  unfold Dominant at h
  push Not at h
  obtain ⟨f,hf,hzero,y,hy⟩ := h
  obtain ⟨P,hP⟩ := as_polynomial hf
  exact ⟨P,fun e => hy (by rw [hP,e,map_zero]),fun p hp => (hP _).symm.trans (hzero p hp)⟩

end EAC.ResultI.StrictCone
end
