module
public import SlabHilbert14
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K : Type*} [Field K] {n : ℕ}

def coordWeight (i : Fin n) : (Fin n → ℤ) →+ ℝ where
  toFun a := (a i : ℝ)
  map_zero' := by simp
  map_add' := by simp

theorem width_subset {A : Type*} [AddCommGroup A] (w : A →+ ℝ) {F G : K[A]}
    (hG : G ≠ 0) (h : G.coeff.support ⊆ F.coeff.support) :
    directionalWidth w G ≤ directionalWidth w F := by
  obtain ⟨a,ha,ea⟩ := attain_topWeight w hG
  obtain ⟨b,hb,eb⟩ := attain_topWeight (-w) hG
  unfold directionalWidth
  rw [← ea,← eb]
  exact add_le_add (le_topWeight _ (h ha)) (le_topWeight _ (h hb))

theorem single_of_zero_width {G : LaurentRing K n} (hG : G ≠ 0)
    (hw : ∀ i, directionalWidth (coordWeight i) G ≤ 0) :
    ∃ b c, c ≠ 0 ∧ G = single b c := by
  obtain ⟨b,hb⟩ := support_ne hG
  have unique (a : Fin n → ℤ) (ha : a ∈ G.coeff.support) : a = b := by
    ext i
    have bound (u v : Fin n → ℤ) (hu : u ∈ G.coeff.support) (hv : v ∈ G.coeff.support) :
        (u i : ℝ) ≤ (v i : ℝ) := by
      have hu' := le_topWeight (coordWeight i) hu
      have hv' := le_topWeight (-coordWeight i) hv
      have hw' := hw i
      change (u i : ℝ) ≤ _ at hu'
      change -(v i : ℝ) ≤ _ at hv'
      unfold directionalWidth at hw'
      linarith
    exact_mod_cast le_antisymm (bound a b ha hb) (bound b a hb ha)
  refine ⟨b, G.coeff b, Finsupp.mem_support_iff.mp hb, ?_⟩
  ext a
  by_cases hab : b = a
  · subst a; simp
  · have h : a ∉ G.coeff.support := fun ha => hab (unique a ha).symm
    simp [coeff_single,hab,Finsupp.notMem_support_iff.mp h]

/-- No nonempty proper subsum of a Laurent polynomial is divisible by the
    original polynomial, even over a non-algebraically-closed coefficient field. -/
theorem not_dvd_proper_subsum (F : LaurentRing K n) (J : Finset (Fin n → ℤ))
    (hne : J.Nonempty) (hJ : J ⊂ F.coeff.support) :
    ¬ F ∣ keep F (fun a => a ∈ J) := by
  classical
  let U := keep F (fun a => a ∈ J)
  have su : U.coeff.support = J := by
    rw [show U = _ from rfl,keep_support]
    ext a; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hJ.subset h)
  have hu : U ≠ 0 := by
    intro e
    rw [← su,e] at hne
    simp at hne
  have hf : F ≠ 0 := fun e => by simpa [e] using hne.mono hJ.subset
  rintro ⟨G,eq⟩
  change U = F*G at eq
  have hG : G ≠ 0 := fun e => hu (by rw [eq,e,mul_zero])
  have w i : directionalWidth (coordWeight i) G ≤ 0 := by
    have h := width_subset (coordWeight i) hu (su ▸ hJ.subset)
    rw [eq,width_mul _ hf hG] at h
    linarith
  obtain ⟨a,c,hc,rfl⟩ := single_of_zero_width hG w
  have eqc := congrArg (fun x : LaurentRing K n => x.coeff.support.card) eq
  rw [support_coeff_mul_single F c (fun _ => mul_eq_zero.trans (or_iff_left hc)) a,
    Finset.card_map,su] at eqc
  exact (Finset.card_lt_card hJ).ne eqc

/-- The Laurent ambient dimension is the number of torus coordinates, not
    twice that number (adding inverse variables does not increase it). -/
theorem laurent_dim {m : ℕ} (z : Fin m → LaurentRing K n) (hz : AlgebraicIndependent K z) :
    m ≤ n := by
  classical
  let inc := polynomialIncl (K := K) (r := n)
  let _ : Algebra (MvPolynomial (Fin n) K) (LaurentRing K n) := inc.toAlgebra
  have inj : Function.Injective inc := mapDomain_injective (R := K) exps_injective
  have _ : FaithfulSMul (MvPolynomial (Fin n) K) (LaurentRing K n) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  have _ : IsScalarTower K (MvPolynomial (Fin n) K) (LaurentRing K n) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change single 0 x = polynomialIncl (single 0 x)
      simp [incl_single]
  let T : Submonoid (MvPolynomial (Fin n) K) :=
    {carrier := {b | IsUnit (inc b)},one_mem' := by simp,
     mul_mem' := fun ha hb => by simpa only [Set.mem_ofPred_eq,map_mul] using ha.mul hb}
  have _ : IsLocalization T (LaurentRing K n) := by
    apply (isLocalization_iff T (LaurentRing K n)).mpr
    refine ⟨fun y => y.property,?_,?_⟩
    · intro z
      obtain ⟨a,b,hb,eq⟩ := laurent_fraction z
      exact ⟨⟨a,⟨b,hb⟩⟩,eq⟩
    · intro a b hab
      exact ⟨1,by rw [inj hab]⟩
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) K) (LaurentRing K n) :=
    IsLocalization.isAlgebraic _ T
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp (A := LaurentRing K n)
  have bound := (hz.lift_cardinalMk_le_trdeg).trans hb.lift_cardinalMk_eq_trdeg.ge
  simpa using bound

/-- A nonzero element killed by specialization is transcendental over lifts of
    any independent family downstairs. The target need not itself be a domain. -/
theorem extend_at_kernel {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) {ι : Type*} (z : ι → R)
    (hz : AlgebraicIndependent K (φ ∘ z)) {x : R} (hx : x ≠ 0) (hk : φ x = 0) :
    AlgebraicIndependent K (fun t : Option ι => t.elim x z) := by
  let T := Algebra.adjoin K (Set.range z)
  have reflects (b : T) (h : φ b.val = 0) : b = 0 := by
    have hmem := b.property
    change b.val ∈ Algebra.adjoin K (Set.range z) at hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨p,hp⟩ := hmem
    change MvPolynomial.aeval z p = b.val at hp
    rw [← hp,MvPolynomial.comp_aeval_apply] at h
    have hzero : p = 0 := (algebraicIndependent_iff.mp hz) p h
    apply Subtype.ext
    rw [← hp,hzero,map_zero]; rfl
  apply ((AlgebraicIndependent.of_comp φ hz).option_iff_transcendental x).mpr
  rw [transcendental_iff]
  intro p
  have constant_zero (q : Polynomial T) (h : Polynomial.aeval x q = 0) : q.coeff 0 = 0 := by
    apply reflects
    have hh := congrArg φ h
    rw [Polynomial.aeval_def,show φ (q.eval₂ (algebraMap T R) x) =
      q.eval₂ (φ.toRingHom.comp (algebraMap T R)) (φ x) from
        Polynomial.hom_eval₂ q _ _ _,hk,Polynomial.eval₂_at_zero] at hh
    rw [map_zero φ] at hh
    exact hh
  induction p using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a h0 ha ih =>
    intro he
    have h := constant_zero (p+Polynomial.C a) he
    simp [h0,ha] at h
  | MX p _ ih =>
    intro he
    rw [map_mul,Polynomial.aeval_X] at he
    rw [ih ((mul_eq_zero.mp he).resolve_right hx),zero_mul]

theorem cut_dimension {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (hsurj : Function.Surjective φ)
    {x : R} (hx : x ≠ 0) (hk : φ x = 0) {d m : ℕ}
    (hR : ∀ m (z : Fin m → R), AlgebraicIndependent K z → m ≤ d)
    (u : Fin m → S) (hu : AlgebraicIndependent K u) : m+1 ≤ d := by
  choose z hz using fun i => hsurj (u i)
  have e : φ ∘ z = u := funext hz
  exact hR (m+1) _ ((extend_at_kernel φ z (e ▸ hu) hx hk).comp _
    (finSuccEquiv m).injective)

/-- Cutting an irreducible Laurent hypersurface by any additional nonzero
    equation on it drops dimension twice, even for the full radical ideal
    of a possibly reducible or empty exceptional set. -/
theorem bad_codimension_two (F E : LaurentRing K n) (hF : Irreducible F) (hE : ¬ F ∣ E)
    (I : Ideal (LaurentRing K n)) (hfI : F ∈ I) (heI : E ∈ I)
    {m : ℕ} (z : Fin m → LaurentRing K n ⧸ I) (hz : AlgebraicIndependent K z) :
    m+2 ≤ n := by
  let _ : UniqueFactorizationMonoid (LaurentRing K n) := laurent_ufd
  let J := Ideal.span ({F} : Set (LaurentRing K n))
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF.prime
  have hJI : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfI)
  have e : (Ideal.Quotient.mk J) E ≠ 0 := fun he =>
    hE (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he))
  let φ := Ideal.Quotient.factorₐ K hJI
  have hk : φ (Ideal.Quotient.mk J E) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr heI
  have hJdim (m : ℕ) (v : Fin m → LaurentRing K n ⧸ J) (hv : AlgebraicIndependent K v) :
      m+1 ≤ n := cut_dimension (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective hF.ne_zero
        (Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton_self F)
        (fun _ => laurent_dim) v hv
  have hin : m+1 ≤ n-1 := cut_dimension φ (Ideal.Quotient.factor_surjective hJI) e hk
    (fun m z hz => by have h := hJdim m z hz; omega) z hz
  omega

/-- Actual exceptional equation and every nonempty proper partial-sum equation
    are combined into a single cut on the original irreducible hypersurface. -/
def badEquation (F E : LaurentRing K n) : LaurentRing K n :=
  E * ∏ J ∈ F.coeff.support.powerset.filter (fun J => J.Nonempty ∧ J ⊂ F.coeff.support),
    keep F (fun a => a ∈ J)

def badIdeal (F E : LaurentRing K n) : Ideal (LaurentRing K n) :=
  (Ideal.span ({F,badEquation F E} : Set (LaurentRing K n))).radical

theorem badEquation_not_dvd (F E : LaurentRing K n) (hF : Irreducible F) (hE : ¬ F ∣ E) :
    ¬ F ∣ badEquation F E := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing K n) := laurent_ufd
  intro h
  obtain he | hp := hF.prime.dvd_or_dvd h
  · exact hE he
  apply (hF.prime.not_dvd_finsetProd (fun J hJ => not_dvd_proper_subsum F J
    (Finset.mem_filter.mp hJ).2.1 (Finset.mem_filter.mp hJ).2.2)) hp

theorem badIdeal_le_cut {F E U : LaurentRing K n} (h : U ∣ badEquation F E) :
    badIdeal F E ≤ (Ideal.span ({F,U} : Set (LaurentRing K n))).radical := by
  apply Ideal.radical_mono
  apply Ideal.span_le.mpr
  obtain ⟨v,e⟩ := h
  let I := Ideal.span ({F,U} : Set (LaurentRing K n))
  have hu : U ∈ I := Ideal.subset_span (by simp)
  rintro u (rfl|hu')
  · exact Ideal.subset_span (by simp)
  · obtain rfl := Set.mem_singleton_iff.mp hu'
    rw [e]; exact I.mul_mem_right _ hu

theorem badIdeal_proper {F E B : LaurentRing K n} (h : B ∈ badIdeal F E) :
    ProperSums F B ∧ B ∈ (Ideal.span ({F,E} : Set (LaurentRing K n))).radical := by
  classical
  refine ⟨fun J hne hJ => badIdeal_le_cut (F := F) (E := E) ?_ h,
    badIdeal_le_cut (F := F) (E := E) (dvd_mul_right ..) h⟩
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem (fun J => keep F (fun a => a ∈ J))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ.subset,hne,hJ⟩)

/-- Simultaneously for the actual exceptional equation and every proper subsum,
    without a presumed Hilbert estimate. Handles one-dimensional tori by proving
    the whole excluded coordinate ring is zero in that case. -/
theorem bad_slab_count (F E : LaurentRing K n) (hF : Irreducible F) (hE : ¬ F ∣ E)
    (A : ℕ) : ∃ M₀, ∀ M ≥ M₀, A*(M+1)*Module.finrank K (boxSpace (badIdeal F E) (natBox n M))
        < (natBox n M).card := by
  classical
  let I := badIdeal F E
  have H {m : ℕ} (z : Fin m → LaurentRing K n ⧸ I) (hz : AlgebraicIndependent K z) : m+2 ≤ n :=
    bad_codimension_two F (badEquation F E) hF (badEquation_not_dvd F E hF hE) I
      (Ideal.le_radical (Ideal.subset_span (by simp)))
      (Ideal.le_radical (Ideal.subset_span (by simp))) z hz
  by_cases hn : 2 ≤ n
  · exact eventual_slab_count I (d := n-2) (by omega) (fun m z hz => by have h := H z hz; omega) A
  have htr : Subsingleton (LaurentRing K n ⧸ I) := by
    apply not_nontrivial_iff_subsingleton.mp
    intro h
    let z : Fin 0 → LaurentRing K n ⧸ I := Fin.elim0
    have ha : AlgebraicIndependent K z := algebraicIndependent_empty_type_iff.mpr
      (FaithfulSMul.algebraMap_injective ..)
    have hv := H z ha
    omega
  refine ⟨0,fun M _ => ?_⟩
  have hb : boxSpace I (natBox n M) = ⊥ := by ext x; rw [Subsingleton.elim x 0]; simp
  change A*(M+1)*Module.finrank K (boxSpace I (natBox n M)) < _
  rw [hb,card_natBox]
  simp

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
