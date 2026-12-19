module
public import Parent6
@[expose] public section
noncomputable section
open Set MvPolynomial Submodule
namespace EAC.ResultI.Count

abbrev Bi := MvPolynomial Bool ℂ

def bi {A : Type} [CommRing A] [Algebra ℂ A] (Q : Bi) (x y : A) : A :=
  aeval (fun i : Bool => if i then y else x) Q

theorem bi_hom {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (Q : Bi) (x y : A) : f (bi Q x y) = bi Q (f x) (f y) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [bi]
  | add p q h k => simp only [bi,map_add] at *; rw [h,k]
  | mul_X p j h => cases j <;> simp [bi] at * <;> rw [h]

theorem lines (Q : Bi) (x y u v : ℂ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, p.eval z = bi Q (x + z*u) (y + z*v) := by
  refine ⟨bi Q (Polynomial.C x + Polynomial.X * Polynomial.C u)
    (Polynomial.C y + Polynomial.X * Polynomial.C v),fun z => ?_⟩
  rw [← Polynomial.coe_aeval_eq_eval,bi_hom]
  simp; rw [mul_comm u z,mul_comm v z]

theorem line_zero (Q : Bi) (x y u v : ℂ) {S : Set ℂ} (hi : S.Infinite)
    (h : ∀ z ∈ S, bi Q (x + z*u) (y + z*v) = 0) (z : ℂ) :
    bi Q (x + z*u) (y + z*v) = 0 := by
  obtain ⟨p,hp⟩ := lines Q x y u v
  have he := p.eq_zero_of_infinite_isRoot (hi.mono fun w hw => (hp w).trans (h w hw))
  rw [← hp,he,Polynomial.eval_zero]

theorem translate_span {A : Type} [CommRing A] [Algebra ℂ A] (Q : Bi) (x y : A) :
    ∃ W : Submodule ℂ A, W.FG ∧ ∀ u v : ℂ,
      bi Q (x + algebraMap ℂ A u) (y + algebraMap ℂ A v) ∈ W := by
  have hone (z : ℂ) : algebraMap ℂ A z ∈ span ℂ ({1} : Set A) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,fg_span_singleton (1 : A),fun u v => ?_⟩
    rw [bi,aeval_C]
    exact hone a
  | add p q h k =>
    obtain ⟨M,hM,hp⟩ := h
    obtain ⟨N,hN,hq⟩ := k
    refine ⟨_,hM.sup hN,fun u v => ?_⟩
    rw [bi,map_add]
    exact add_mem (mem_sup_left (hp u v)) (mem_sup_right (hq u v))
  | mul_X p j h =>
    obtain ⟨M,hM,hp⟩ := h
    let z := if j then y else x
    refine ⟨_,hM.mul ((fg_span_singleton z).sup (fg_span_singleton (1 : A))),fun u v => ?_⟩
    rw [bi,map_mul,aeval_X]
    apply Submodule.mul_mem_mul (hp u v)
    cases j
    · exact add_mem (mem_sup_left (mem_span_singleton_self x)) (mem_sup_right (hone u))
    · exact add_mem (mem_sup_left (mem_span_singleton_self y)) (mem_sup_right (hone v))

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {a b : Row n}

theorem relation (hq : Generic V q) (hc : AddDim V 1) (a b : Row n) :
    ∃ Q : Bi, Q ≠ 0 ∧ bi Q (form q a 0) (form q b 0) = 0 := by
  have h : ¬ AlgebraicIndependent ℂ (fun i : Bool => if i then form q b 0 else form q a 0) := by
    intro hi
    have hh := hi.cardinalMk_le_trdeg.trans (aff_degree hq hc)
    simp at hh
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q,hQ,hne⟩ := h
  exact ⟨Q,hne,hQ⟩

theorem infinite_values (hq : Generic V q) (hf : Free V) (ha : a ≠ 0) :
    ((fun p : Point n => lin a p.1) '' V).Infinite := by
  classical
  intro h
  let g : ℂ → Point n → ℂ := fun c p => lin a p.1 - c
  have hn (c : ℂ) : q (g c) ≠ 0 := by
    intro he
    obtain ⟨p,hp,hne⟩ := (hf a ha c).1
    have hl : Poly (fun x : Coord n → ℂ => ∑ i, (a i : ℂ) * x (.inl i)) := by
      convert poly_eval (∑ i, C (a i : ℂ) * X (.inl i : Coord n)) using 1
      ext x
      simp
    exact hne (sub_eq_zero.mp (hq.2 _ (hl.sub (Poly.c c)) he p hp))
  have hz : q (∏ c ∈ h.toFinset, g c) = 0 := by
    apply hq.1
    intro p hp
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (h.mem_toFinset.mpr (mem_image_of_mem _ hp)) (sub_self _)
  rw [map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hn i) hz

end EAC.ResultI.Count
end
