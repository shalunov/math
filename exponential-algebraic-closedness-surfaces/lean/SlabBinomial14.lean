module
public import SlabSurvivor14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K A H : Type*} [Field K] [AddCommGroup A] [AddCommGroup H]

/-- Retain the indicated terms of a Laurent polynomial with their exact coefficients. -/
def keep (F : AddMonoidAlgebra K A) (P : A → Prop) : AddMonoidAlgebra K A := by
  classical
  exact .ofCoeff (F.coeff.filter P)

omit [AddCommGroup A] in
theorem keep_coeff (F : AddMonoidAlgebra K A) (P : A → Prop) (a : A) [Decidable (P a)] :
    (keep F P).coeff a = if P a then F.coeff a else 0 := by
  classical
  by_cases h : P a <;> simp [keep,h]

omit [AddCommGroup A] in
theorem keep_support (F : AddMonoidAlgebra K A) (P : A → Prop) [DecidablePred P] :
    (keep F P).coeff.support = F.coeff.support.filter P := by
  classical
  ext a
  by_cases h : P a <;> simp [Finsupp.mem_support_iff,keep_coeff,h]

theorem keep_sub (F G : AddMonoidAlgebra K A) (P : A → Prop) :
    keep (F-G) P = keep F P - keep G P := by
  classical
  ext a
  by_cases h : P a <;> simp [keep_coeff,h]

theorem keep_shift (proj : A →+ H) (j : H) (a : A) (c : K) (Q : AddMonoidAlgebra K A)
    (ha : proj a = 0) : keep (single a c*Q) (fun x => proj x = j) =
      single a c*keep Q (fun x => proj x = j) := by
  classical
  ext t
  by_cases h : proj t = j <;> simp [keep_coeff,coeff_single_mul_apply,map_add,map_neg,ha,h]

/-- A binomial dividing F also divides each subsum of F in a class of exponents
    modulo its difference direction. No algebraic closure or algebraic independence
    of exponentially moving functions is needed. -/
theorem binomial_dvd_class (proj : A →+ H) (j : H) (a : A) (c : K)
    (F : AddMonoidAlgebra K A) (ha : proj a = 0)
    (h : single a 1 - single 0 c ∣ F) :
    single a 1 - single 0 c ∣ keep F (fun x => proj x = j) := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨keep Q (fun x => proj x = j),?_⟩
  rw [sub_mul,keep_sub,keep_shift proj j a 1 Q ha,keep_shift proj j 0 c Q (map_zero proj),sub_mul]

/-- The forbidden proper subsum is an explicit nonempty proper subset of the
    *same* specialized support, not a new vanishing polynomial on an unrelated set. -/
theorem binomial_proper_subsum (a : A) (c : K) (F : AddMonoidAlgebra K A)
    (h : single a 1 - single 0 c ∣ F)
    (span : ∃ u ∈ F.coeff.support, ∃ v ∈ F.coeff.support, u-v ∉ AddSubgroup.zmultiples a) :
    ∃ J : Finset A, J.Nonempty ∧ J ⊂ F.coeff.support ∧
      single a 1 - single 0 c ∣ keep F (fun t => t ∈ J) := by
  classical
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples a)
  obtain ⟨u,hu,v,hv,hnot⟩ := span
  have hsep : π v ≠ π u := fun e => hnot (QuotientAddGroup.eq_iff_sub_mem.mp e.symm)
  let J := F.coeff.support.filter fun t => π t = π u
  have huJ : u ∈ J := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have hvJ : v ∉ J := fun h => hsep (Finset.mem_filter.mp h).2
  refine ⟨J,⟨u,huJ⟩,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,
    fun e => hvJ (e ▸ hv)⟩,?_⟩
  have ha : π a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples a)
  have eq : keep F (fun t => t ∈ J) = keep F (fun t => π t = π u) := by
    ext t
    by_cases ht : t ∈ F.coeff.support
    · simp [keep_coeff,J,Finsupp.mem_support_iff.mp ht]
    · simp [keep_coeff,J,Finsupp.notMem_support_iff.mp ht]
  rw [eq]
  exact binomial_dvd_class π (π u) a c F ha h

/-- Slab-test proper-subsum exclusion: a surviving factor cannot be associated
    to a character binomial when F's support is not contained in a coset of its
    cyclic exponent subgroup. Applies in particular to every primitive binomial. -/
theorem survivor_not_binomial {F B G : AddMonoidAlgebra K A} (hGF : G ∣ F) (hGB : ¬G ∣ B)
    (proper : ∀ J : Finset A, J.Nonempty → J ⊂ F.coeff.support →
      G ∣ keep F (fun t => t ∈ J) → G ∣ B)
    (a : A) (c : K)
    (span : ∃ u ∈ F.coeff.support, ∃ v ∈ F.coeff.support, u-v ∉ AddSubgroup.zmultiples a) :
    ¬ Associated G (single a 1 - single 0 c) := by
  intro he
  obtain ⟨J,hJ,hss,hdiv⟩ := binomial_proper_subsum a c F (he.symm.dvd.trans hGF) span
  exact hGB (proper J hJ hss (he.dvd.trans hdiv))


/-- Integer rank of the affine span of the specialized Laurent support. -/
def supportDirections (F : AddMonoidAlgebra K A) : Submodule ℤ A :=
  Submodule.span ℤ {v | ∃ x ∈ F.coeff.support, ∃ y ∈ F.coeff.support, x-y = v}

theorem escapes_cyclic (F : AddMonoidAlgebra K A) (h : 2 ≤ Module.finrank ℤ (supportDirections F))
    (a : A) : ∃ u ∈ F.coeff.support, ∃ v ∈ F.coeff.support, u-v ∉ AddSubgroup.zmultiples a := by
  classical
  by_contra! hall
  have incl : supportDirections F ≤ Submodule.span ℤ ({a} : Set A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hall x hx y hy)
    exact Submodule.mem_span_singleton.mpr ⟨m,hm⟩
  have hfin : Module.finrank ℤ (Submodule.span ℤ ({a} : Set A)) ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℤ) ({a} : Set A))
  exact (by omega : ¬ 2 ≤ 1) (h.trans ((Submodule.finrank_mono incl).trans hfin))

/-- The proper-sum radical memberships that are preserved after shrinking the
    base in the slab test. -/
def ProperSums (F B : AddMonoidAlgebra K A) : Prop :=
  ∀ J : Finset A, J.Nonempty → J ⊂ F.coeff.support →
    B ∈ (Ideal.span ({F,keep F (fun t => t ∈ J)} : Set (AddMonoidAlgebra K A))).radical

theorem consequence_properSums {F B G : AddMonoidAlgebra K A} (h : ProperSums F B)
    (hg : Prime G) (hGF : G ∣ F) (J : Finset A) (hne : J.Nonempty)
    (hss : J ⊂ F.coeff.support) (hJ : G ∣ keep F (fun t => t ∈ J)) : G ∣ B := by
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (h J hne hss)
  have hincl : Ideal.span ({F,keep F (fun t => t ∈ J)} : Set (AddMonoidAlgebra K A)) ≤
      Ideal.span ({G} : Set (AddMonoidAlgebra K A)) := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact Ideal.mem_span_singleton.mpr hGF
    exact Ideal.mem_span_singleton.mpr hJ
  exact hg.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp (hincl hn))

/-- The surviving irreducible Laurent factor avoids the indicated equation
    and is not associated to *any* character binomial whenever the support has
    affine rank at least two. No restriction on the coefficients or the weight ties. -/
theorem slab_nonbinomial [CharZero K] {r : ℕ} (wt : (Fin r → ℤ) →+ ℝ)
    {F B : LaurentRing K r} (hf : F ≠ 0) (hb : B ≠ 0)
    (hwidth : (F.coeff.support.card - 1 : ℕ) * directionalWidth wt B < directionalWidth wt F)
    (hproper : ProperSums F B) (hr : 2 ≤ Module.finrank ℤ (supportDirections F)) :
    ∃ G : LaurentRing K r, Irreducible G ∧ G ∣ F ∧ ¬G ∣ B ∧
      ∀ (a : Fin r → ℤ) (c : K), ¬Associated G (single a 1 - single 0 c) := by
  let _ : UniqueFactorizationMonoid (LaurentRing K r) := laurent_ufd
  obtain ⟨G,hG,hGF,hGB⟩ := slab_factor wt hf hb hwidth
  exact ⟨G,hG,hGF,hGB,fun a c => survivor_not_binomial hGF hGB
    (consequence_properSums hproper hG.prime hGF) a c (escapes_cyclic F hr a)⟩

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
