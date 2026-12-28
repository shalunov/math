module
public import EACTightTranscendence2A
public import Cylinder
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Theorem 2A. Change of coefficients at a generic point

The complex scalar field of the ambient generic point is moved to the
algebraic closure of the paired base field. The new coefficients fix an
arbitrary specified field of definition and send the chosen complex point
to the coordinates of that base. Only finitely many coefficients are
needed for the defining equations.
-/
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial EAC.ResultI
namespace EAC.Theorem2A

variable {ι L F R : Type} [Field L] [IsAlgClosed L] [Field F] [Algebra F ℂ]

theorem equiv_of_countable_embedding [CommRing R] [IsDomain R] [Algebra R ℂ] [Module.IsTorsionFree R ℂ]
    (hc : #R ≤ ℵ₀) (hL : #L = #ℂ) (f : R →+* L) (hf : Function.Injective f) :
    ∃ e : ℂ ≃+* L, ∀ r, e (algebraMap R ℂ r) = f r := by
  classical
  let _ : Algebra R L := f.toAlgebra
  have : Module.IsTorsionFree R L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have := Complex.ofReal_injective.uncountable
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs hc aleph0_lt_mk
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht hc (by rw [hL]; exact aleph0_lt_mk)
  obtain ⟨b⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (h₁.symm.trans (hL.symm.trans h₂))
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let A := Algebra.adjoin R (range ((↑) : s → ℂ))
  let B := Algebra.adjoin R (range ((↑) : t → L))
  let φ : A ≃ₐ[R] B :=
    (hs.1.aevalEquiv.symm.trans (renameEquiv R b)).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ L φ.toRingEquiv,fun r => ?_⟩
  have e := IsAlgClosure.equivOfEquiv_algebraMap ℂ L φ.toRingEquiv (algebraMap R A r)
  exact e.trans (congrArg ((↑) : B → L) (φ.commutes r))

omit [IsAlgClosed L] in
theorem lift_coordinates {x : ι → ℂ} {y : ι → L} [Algebra F L]
    (h : ∀ P : MvPolynomial ι F, aeval x P = 0 ↔ aeval y P = 0) :
    ∃ φ : Algebra.adjoin F (range x) →ₐ[F] L, Function.Injective φ ∧
      ∀ i, φ ⟨x i,Algebra.subset_adjoin (mem_range_self i)⟩ = y i := by
  let A := Algebra.adjoin F (range x)
  let u : ι → A := fun i => ⟨x i,Algebra.subset_adjoin (mem_range_self i)⟩
  have he (P : MvPolynomial ι F) : (aeval u P).val = aeval x P :=
    DFunLike.congr_fun (comp_aeval u A.val) P
  have hs : Function.Surjective (aeval (R := F) u) := by
    intro w
    have hw : w.val ∈ Algebra.adjoin F (range x) := w.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hw
    obtain ⟨P,hP⟩ := hw
    exact ⟨P,Subtype.ext ((he P).trans hP)⟩
  have hk : RingHom.ker (aeval (R := F) u).toRingHom ≤
      RingHom.ker (aeval (R := F) y).toRingHom := by
    intro P hP
    change aeval (R := F) u P = 0 at hP
    exact (h P).mp ((he P).symm.trans (congrArg Subtype.val hP))
  let φ := AlgHom.liftOfSurjective (aeval (R := F) u) hs (aeval (R := F) y) hk
  have hp (P : MvPolynomial ι F) : φ (aeval u P) = aeval y P :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  refine ⟨φ,?_,fun i => ?_⟩
  · intro v w hvw
    obtain ⟨P,hP⟩ := hs (v-w)
    have h0 : aeval y P = 0 := by rw [← hp,hP,map_sub,hvw,sub_self]
    exact sub_eq_zero.mp (hP.symm.trans (Subtype.ext ((he P).trans ((h P).mpr h0))))
  simpa only [aeval_X] using hp (X i)

theorem change_coordinates [Finite ι] [Countable F] (hL : #L = #ℂ)
    (g : ℂ →+* L) (x : ι → ℂ) (y : ι → L)
    (h : ∀ P : MvPolynomial ι F,
      aeval x P = 0 ↔ eval₂Hom (g.comp (algebraMap F ℂ)) y P = 0) :
    ∃ e : ℂ ≃+* L, (∀ c : F, e (algebraMap F ℂ c) = g (algebraMap F ℂ c)) ∧
      ∀ i, e (x i) = y i := by
  let _ : Algebra F L := (g.comp (algebraMap F ℂ)).toAlgebra
  obtain ⟨φ,hφ,hy⟩ := lift_coordinates (x := x) (y := y) (F := F) h
  let A := Algebra.adjoin F (range x)
  have hc : #A ≤ ℵ₀ := by
    have h' := Algebra.adjoin_range_eq_range_aeval (R := F) x
    change #↥(Algebra.adjoin F (range x)) ≤ ℵ₀
    rw [h']
    change #↥(range (aeval (R := F) x)) ≤ ℵ₀
    exact mk_range_le.trans (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  obtain ⟨e,he⟩ := equiv_of_countable_embedding (R := A) hc hL φ.toRingHom
    (show Function.Injective φ.toRingHom from hφ)
  exact ⟨e,fun c => (he (algebraMap F A c)).trans (φ.commutes c),
    fun i => (he ⟨x i,Algebra.subset_adjoin (mem_range_self i)⟩).trans (hy i)⟩

/-- Holding a finite set of coefficients fixed preserves the full ideal
of relations, even though the ideal is tested with all complex polynomials. -/
theorem finite_controls [Finite ι] (S : Set (MvPolynomial ι ℂ)) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ {K : Type} [Field K] (f g : ℂ →+* K) (z : ι → K),
      EqOn f g D → (∀ P ∈ S, eval₂Hom f z P = 0) → ∀ P ∈ S, eval₂Hom g z P = 0 := by
  classical
  obtain ⟨s,hs,hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Ideal.span S))
  let D := ⋃ P ∈ (s : Set (MvPolynomial ι ℂ)), P.coeff '' (↑P.support)
  refine ⟨D,s.finite_toSet.biUnion (fun P _ => (P.support.finite_toSet.image _)),?_⟩
  intro K _ f g z he h P hP
  have hl : Ideal.span S ≤ RingHom.ker (eval₂Hom g z) := by
    rw [show Ideal.span S = Ideal.span (↑s) from hs']
    apply Ideal.span_le.mpr
    intro Q hQ
    apply RingHom.mem_ker.mpr
    refine Eq.trans ?_ (h _ (hs hQ))
    change eval₂ g z Q = eval₂ f z Q
    rw [eval₂_eq,eval₂_eq]
    exact Finset.sum_congr rfl fun d hd =>
      congrArg (· * _) (he (mem_iUnion₂.mpr ⟨Q,hQ,mem_image_of_mem _ hd⟩)).symm
  exact RingHom.mem_ker.mp (hl (Ideal.subset_span hP))


variable {K : Type} [Field K] [Algebra ℂ K] {n k : ℕ}

/-- Algebraic closure in the ambient generic overfield of the field
generated over the original complex scalars by the given coordinates. -/
abbrev baseClosure (z : ι → K) :=
  algebraicClosure (IntermediateField.adjoin ℂ (range z)) K

def baseMap (z : ι → K) : ℂ →+* baseClosure z :=
  (algebraMap (IntermediateField.adjoin ℂ (range z)) (baseClosure z)).comp
    (algebraMap ℂ (IntermediateField.adjoin ℂ (range z)))

def baseTuple (z : ι → K) (i : ι) : baseClosure z :=
  algebraMap (IntermediateField.adjoin ℂ (range z)) (baseClosure z)
    ⟨z i,IntermediateField.subset_adjoin ℂ _ (mem_range_self i)⟩

theorem baseClosure_card [Finite ι] (z : ι → K) : #↥(baseClosure z) = #ℂ := by
  have := Complex.ofReal_injective.uncountable
  have hc : ℵ₀ ≤ #ℂ := aleph0_lt_mk.le
  exact le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℂ (range z))
      (baseClosure z)).trans (max_le
        ((IntermediateField.cardinalMk_adjoin_le ℂ (range z)).trans
          (max_le (max_le le_rfl (mk_range_le.trans (mk_le_aleph0.trans hc))) hc)) hc))
    (mk_le_of_injective (baseMap z).injective)

theorem countable_coeffField (a : Vec n) : Countable (coeffField a) := by
  have hc : #(pairField a) ≤ ℵ₀ := by
    have := ((finite_range a).union (finite_range (expo a))).to_subtype
    exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  exact mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max (pairField a)
    (coeffField a)).trans (max_le hc le_rfl))

def includeBase (z : ι → K) (e : ℂ ≃+* baseClosure z) : ℂ →+* K :=
  (algebraMap (baseClosure z) K).comp e.toRingHom

theorem shift_point [Finite ι] [Countable F] [IsAlgClosed K] (x : ι → ℂ) (z : ι → K)
    (h : ∀ P : MvPolynomial ι F,
      aeval x P = 0 ↔ aeval z (MvPolynomial.map (algebraMap F ℂ) P) = 0) :
    ∃ e : ℂ ≃+* baseClosure z,
      (∀ c : F, includeBase z e (algebraMap F ℂ c) = algebraMap ℂ K (algebraMap F ℂ c)) ∧
      ∀ i, includeBase z e (x i) = z i := by
  let _ : IsAlgClosed (baseClosure z) :=
    IsAlgClosure.isAlgClosed (IntermediateField.adjoin ℂ (range z))
  have hh (P : MvPolynomial ι F) : aeval x P = 0 ↔
      eval₂Hom ((baseMap z).comp (algebraMap F ℂ)) (baseTuple z) P = 0 := by
    rw [h,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    let v := algebraMap (baseClosure z) K
    rw [← (map_eq_zero_iff v v.injective)]
    have he : v.comp (eval₂Hom ((baseMap z).comp (algebraMap F ℂ)) (baseTuple z)) =
        eval₂Hom ((algebraMap ℂ K).comp (algebraMap F ℂ)) z := by
      ext i
      · simp only [RingHom.comp_apply,eval₂Hom_C]
        rfl
      · simp only [RingHom.comp_apply,eval₂Hom_X']
        rfl
    exact Iff.of_eq (congrArg (fun φ : MvPolynomial ι F →+* K => φ P = 0) he.symm)
  obtain ⟨e,h₁,h₂⟩ := change_coordinates (F := F) (baseClosure_card z)
    (baseMap z) x (baseTuple z) hh
  exact ⟨e,fun c => congrArg ((↑) : baseClosure z → K) (h₁ c),
    fun i => congrArg ((↑) : baseClosure z → K) (h₂ i)⟩

/-- An actual point on V whose relations with coefficients in F all
hold identically on V. -/
def GenericOver (F : Type) [Field F] [Algebra F ℂ] (V : Set (Point n)) (p : Point n) :=
  p ∈ V ∧ ∀ P : MvPolynomial (Coord n) F,
    aeval (coords p) P = 0 → ∀ t ∈ V, aeval (coords t) P = 0

abbrev atPair (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (i : Coord k) :=
  q (fun p => block A p i)

theorem eval_map_complex (v : ι → ℂ) (P : MvPolynomial ι F) :
    eval v (MvPolynomial.map (algebraMap F ℂ) P) = aeval v P := by
  rw [← aeval_eq_eval,aeval_eq_eval₂Hom,eval₂Hom_map_hom,aeval_eq_eval₂Hom]
  rfl

theorem shift_projection [Countable F] [IsAlgClosed K] {V : Set (Point n)}
    (hc : ClosedG V) {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic V q)
    {A : Rows k n} {p : Point k} (hp : GenericOver F (imageClosure V A) p) :
    ∃ e : ℂ ≃+* baseClosure (atPair q A),
      (∀ c : F, includeBase (atPair q A) e (algebraMap F ℂ c) =
        algebraMap ℂ K (algebraMap F ℂ c)) ∧
      ∀ i, includeBase (atPair q A) e (coords p i) = atPair q A i := by
  apply shift_point (F := F)
  intro P
  let Q := MvPolynomial.map (algebraMap F ℂ) P
  change aeval (coords p) P = 0 ↔ aeval (fun i => q (fun x => block A x i)) Q = 0
  rw [← q_eval q (block A)]
  constructor
  · intro h
    exact hq.1 _ (fun t ht => (eval_map_complex _ P).trans (hp.2 P h _ (map_into hc A ht)))
  intro h
  rw [← eval_map_complex]
  exact hp.1.2 _ (poly_eval Q) (q_project hc hq A (poly_eval Q) h)

end EAC.Theorem2A
end
