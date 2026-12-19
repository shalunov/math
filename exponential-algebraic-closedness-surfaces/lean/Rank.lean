module
public import Slice
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] {n k d : ℕ} {ι : Type}
  {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

abbrev geom (K : Type) [Field K] [Algebra ℂ K] := AlgebraicIndependent.matroid ℂ K
def ran (q : (Point n → ℂ) →ₐ[ℂ] K) (F : Point n → ι → ℂ) :=
  range (fun j => q (fun p => F p j))

theorem rank_high (hq : Generic V q) {F : Point n → ι → ℂ}
    (h : (d : Cardinal) ≤ (geom K).cRk (ran q F)) : AtLeast V F d := by
  obtain ⟨B,hB⟩ := (geom K).exists_isBasis (ran q F) (by
    simp [geom,AlgebraicIndependent.matroid_e])
  rw [← hB.cardinalMk_eq_cRk, ← mk_fin] at h
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp h
  have hI : AlgebraicIndependent ℂ ((↑) : B → K) := hB.indep
  have hh : ∀ i, ∃ j, q (fun p => F p j) = (u i).val := fun i => hB.subset (u i).property
  choose s hs using hh
  have hi : Function.Injective s := by
    intro i j he
    apply u.injective
    exact Subtype.ext ((hs i).symm.trans (by rw [he,hs]))
  refine ⟨⟨s,hi⟩,?_⟩
  intro f hf hz t
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hz ⊢
  have hv := hq.1 _ hz
  rw [q_eval] at hv
  change aeval (fun j => q (fun p => F p (s j))) P = 0 at hv
  simp_rw [hs] at hv
  have eq := (algebraicIndependent_iff_injective_aeval.mp
    (hI.comp u u.injective)) (hv.trans (map_zero _).symm)
  rw [eq,map_zero]

theorem rank_bound (hq : Generic V q) {F : Point n → ι → ℂ}
    (h : ¬ AtLeast V F (d+1)) : (geom K).cRk (ran q F) ≤ d := by
  by_contra! hl
  exact h (rank_high hq (by rw [Nat.cast_add,Nat.cast_one]; exact natCast_add_one_le_iff.mpr hl))

def RegularFn (F : Point n → ℂ) :=
  ∃ g h : (Coord n → ℂ) → ℂ, Poly g ∧ Poly h ∧ ∀ p : Point n, Torus p.2 →
    h (coords p) ≠ 0 ∧ F p * h (coords p) = g (coords p)

theorem regular_poly {F : Point n → ι → ℂ} (h : ∀ i, RegularFn (fun p => F p i))
    {f : (ι → ℂ) → ℂ} (hf : Poly f) : RegularFn (fun p => f (F p)) := by
  induction hf with
  | c a => exact ⟨_,_,Poly.c a, Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩
  | x i => exact h i
  | add _ _ h1 h2 =>
    obtain ⟨g,h,hg,hh,he⟩ := h1
    obtain ⟨u,v,hu,hv,he'⟩ := h2
    refine ⟨_,_,(hg.mul hv).add (hu.mul hh),hh.mul hv,fun p hp =>
      ⟨mul_ne_zero (he p hp).1 (he' p hp).1,?_⟩⟩
    rw [← (he p hp).2,← (he' p hp).2]
    ring
  | mul _ _ h1 h2 =>
    obtain ⟨g,h,hg,hh,he⟩ := h1
    obtain ⟨u,v,hu,hv,he'⟩ := h2
    refine ⟨_,_,hg.mul hu,hh.mul hv,fun p hp =>
      ⟨mul_ne_zero (he p hp).1 (he' p hp).1,?_⟩⟩
    rw [← (he p hp).2,← (he' p hp).2]
    ring

theorem rank_low (hc : ClosedG V) (hq : Generic V q) {F : Point n → ι → ℂ}
    (h : ∀ i, RegularFn (fun p => F p i)) (hd : AtLeast V F d) :
    (d : Cardinal) ≤ (geom K).cRk (ran q F) := by
  obtain ⟨u,hu⟩ := hd
  have H := indep_of_dominant (q := q) hu (by
    intro f hf he
    obtain ⟨g,r,hg,_,ha⟩ := regular_poly (F := fun p i => F p (u i)) (fun i => h _) hf
    have eq := q_zero hq (f := (fun p => f (fun i => F p (u i))) * (fun p => r (coords p)))
      (g := fun p => g (coords p)) (fun p hp => (ha p (hc.1 p hp)).2)
    rw [map_mul,he,zero_mul] at eq
    intro p hp
    exact (mul_eq_zero.mp (((ha p (hc.1 p hp)).2).trans (hq.2 g hg eq.symm p hp))).resolve_right
      (ha p (hc.1 p hp)).1)
  have hI : (geom K).Indep (range (fun i => q (fun p => F p (u i)))) := H.to_subtype_range
  rw [← mk_fin, ← mk_range_eq _ H.injective]
  exact hI.cardinalMk_le_cRk_of_subset (by rintro _ ⟨i,rfl⟩; exact ⟨u i,rfl⟩)

theorem additive_span (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :
    ran q (fun p => addMap A p.1) ⊆ (geom K).closure (ran q Prod.fst) := by
  rintro _ ⟨i,rfl⟩
  let S := Algebra.adjoin ℂ (ran q Prod.fst)
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  have he : (fun p : Point n => addMap A p.1 i) =
      ∑ j, (algebraMap ℂ (Point n → ℂ) (A i j)) * (fun p => p.1 j) := by
    funext p
    rw [Finset.sum_apply]
    rfl
  change q (fun p => addMap A p.1 i) ∈ Subalgebra.algebraicClosure S K
  rw [he,map_sum]
  have hm : (∑ j, q (algebraMap ℂ (Point n → ℂ) (A i j) * fun p => p.1 j)) ∈ S := by
    refine S.sum_mem (fun j _ => ?_)
    rw [map_mul,q.commutes]
    exact S.mul_mem (S.algebraMap_mem _) (Algebra.subset_adjoin ⟨j,rfl⟩)
  exact (Subalgebra.algebraicClosure S K).algebraMap_mem (⟨_,hm⟩ : S)

def axSet (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :=
  ran q (fun p => addMap A p.1)
def mySet (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :=
  ran q (fun p => monMap A p.2)

theorem ran_joint (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :
    ran q (joint A) = ran q Prod.fst ∪ mySet q A := by
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

theorem ran_pair (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :
    ran q (fun p => coords (pairMap A p)) = axSet q A ∪ mySet q A := by
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

theorem joint_low (hc : ClosedG V) (hq : Generic V q) {A : Rows k n}
    (h : AtLeast V (joint A) d) :
    (d : Cardinal) ≤ (geom K).cRk (ran q Prod.fst ∪ mySet q A) := by
  rw [← ran_joint]
  refine rank_low hc hq ?_ h
  rintro (i|i)
  · exact ⟨_,_,Poly.x (.inl i),Poly.c 1, fun p _ => ⟨one_ne_zero,mul_one _⟩⟩
  · exact clear_pair A (Poly.x (.inr i))

theorem projected_low (hc : ClosedG V) (hq : Generic V q) {A : Rows k n}
    (h : AtLeast (imageClosure V A) Prod.fst d) :
    (d : Cardinal) ≤ (geom K).cRk (axSet q A) := by
  obtain ⟨s,hs⟩ := h
  refine rank_low (F := fun p => addMap A p.1) hc hq
    (fun i => clear_pair A (Poly.x (Sum.inl i : Coord k))) ⟨s,?_⟩
  intro f hf hh
  apply hs f hf
  intro p hp
  exact hp.2 _ (hf.comp (fun (x : Coord k → ℂ) i => x (.inl (s i))) (fun _ => Poly.x _)) hh

theorem projection_bound : ProjectionBound := by
  intro n k V A hV _ h
  apply with_generic hV.1.2.1
  intro K _ _ _ q hq
  have hl := projected_low hV.1.1 hq h
  apply hV.2.2.2
  apply rank_high hq
  exact hl.trans (((geom K).cRk_mono (additive_span q A)).trans
    ((geom K).cRk_closure _).le)
end EAC.ResultI
end
