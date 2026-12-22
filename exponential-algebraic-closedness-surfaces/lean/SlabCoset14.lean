module
public import SlabBox14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K A H : Type*} [Field K] [AddCommGroup A] [AddCommGroup H]

def cosetMonomials (D : A →+ H) (c : Multiplicative A →* Kˣ) :
    Multiplicative A →* AddMonoidAlgebra K H where
  toFun a := single (D a.toAdd) ((c a : Kˣ) : K)
  map_one' := by simp [one_def]
  map_mul' a b := by simp [single_mul_single]

def coset (D : A →+ H) (c : Multiplicative A →* Kˣ) :
    AddMonoidAlgebra K A →ₐ[K] AddMonoidAlgebra K H :=
  AddMonoidAlgebra.lift K (AddMonoidAlgebra K H) A (cosetMonomials D c)

theorem coset_single (D : A →+ H) (c : Multiplicative A →* Kˣ) (a : A) (x : K) :
    coset D c (single a x) = single (D a) (x * (c (.ofAdd a) : K)) := by
  simp [coset,cosetMonomials,smul_single,smul_eq_mul]

theorem coset_coeff (D : A →+ H) (c : Multiplicative A →* Kˣ)
    (F : AddMonoidAlgebra K A) (t : H) :
    (coset D c F).coeff t =
      ∑ i ∈ F.coeff.support, if D i = t then F.coeff i * (c (.ofAdd i) : K) else 0 := by
  classical
  have e := congrArg (coset D c) (sum_coeff_single F)
  change coset D c (∑ i ∈ F.coeff.support, single i (F.coeff i)) = _ at e
  rw [← e,map_sum]
  simp only [coset_single,coeff_sum,Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply]

theorem coset_coeff_inside (D : A →+ H) (c : Multiplicative A →* Kˣ)
    (F : AddMonoidAlgebra K A) (h : Set.InjOn D (↑F.coeff.support : Set A)) {a : A}
    (ha : a ∈ F.coeff.support) : (coset D c F).coeff (D a) = F.coeff a * (c (.ofAdd a) : K) := by
  classical
  rw [coset_coeff,Finset.sum_eq_single_of_mem a ha]
  · simp
  intro i hi hn
  have ne : D i ≠ D a := fun e => hn (h hi ha e)
  simp [ne]

theorem coset_support (D : A →+ H) (c : Multiplicative A →* Kˣ)
    (F : AddMonoidAlgebra K A) (h : Set.InjOn D (↑F.coeff.support : Set A)) :
    (coset D c F).coeff.support = F.coeff.support.image D := by
  classical
  ext t
  constructor
  · intro ht
    by_contra hn
    apply Finsupp.mem_support_iff.mp ht
    rw [coset_coeff]
    exact Finset.sum_eq_zero fun i hi => by
      have ne : D i ≠ t := fun e => hn (Finset.mem_image.mpr ⟨i,hi,e⟩)
      simp [ne]
  rintro ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  apply Finsupp.mem_support_iff.mpr
  rw [coset_coeff_inside D c F h ha]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Units.ne_zero _)

theorem coset_card (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F : AddMonoidAlgebra K A} (h : Set.InjOn D (↑F.coeff.support : Set A)) :
    (coset D c F).coeff.support.card = F.coeff.support.card := by
  rw [coset_support D c F h]
  exact Finset.card_image_of_injOn h

theorem coset_nonzero (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F : AddMonoidAlgebra K A} (hf : F ≠ 0)
    (h : Set.InjOn D (↑F.coeff.support : Set A)) : coset D c F ≠ 0 := by
  obtain ⟨a,ha⟩ := support_ne hf
  have ht : D a ∈ (coset D c F).coeff.support := by
    rw [coset_support D c F h]
    exact Finset.mem_image_of_mem _ ha
  intro e
  simp [e] at ht

theorem coset_top (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F : AddMonoidAlgebra K A} (hf : F ≠ 0) (h : Set.InjOn D (↑F.coeff.support : Set A))
    (wt : H →+ ℝ) : topWeight wt (coset D c F) = topWeight (wt.comp D) F := by
  obtain ⟨a,ha,ea⟩ := attain_topWeight wt (coset_nonzero D c hf h)
  obtain ⟨b,hb,eb⟩ := attain_topWeight (wt.comp D) hf
  classical
  rw [coset_support D c F h] at ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  apply le_antisymm
  · rw [← ea]
    exact le_topWeight (wt.comp D) hv
  rw [← eb]
  apply le_topWeight wt
  rw [coset_support D c F h]
  exact Finset.mem_image_of_mem _ hb

theorem coset_width (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F : AddMonoidAlgebra K A} (hf : F ≠ 0) (h : Set.InjOn D (↑F.coeff.support : Set A))
    (wt : H →+ ℝ) : directionalWidth wt (coset D c F) = directionalWidth (wt.comp D) F := by
  unfold directionalWidth
  rw [coset_top D c hf h wt,coset_top D c hf h (-wt)]
  rfl

/-- Restricting a partial sum is the partial sum of the restriction; this holds
    without any injectivity because the selected degree predicate lives downstairs. -/
theorem coset_keep (D : A →+ H) (c : Multiplicative A →* Kˣ)
    (F : AddMonoidAlgebra K A) (P : H → Prop) :
    coset D c (keep F (fun a => P (D a))) = keep (coset D c F) P := by
  classical
  ext t
  rw [coset_coeff,keep_support,Finset.sum_filter,keep_coeff,coset_coeff]
  apply Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
    (show (∑ i ∈ F.coeff.support, if P t then
        (if D i = t then F.coeff i * (c (.ofAdd i):K) else 0) else 0) =
        (if P t then ∑ i ∈ F.coeff.support, if D i = t then F.coeff i * (c (.ofAdd i):K) else 0 else 0)
      by by_cases ht : P t <;> simp [ht])
  by_cases he : D i = t
  · by_cases ht : P t <;> simp [keep_coeff,he,ht]
  by_cases ht : P t <;> simp [he,ht]

/-- All proper-sum radical identities descend under a coset with no collision
    on the support of F. Unlike density-based arguments this applies to any
    specialized coset, including ones with accidental long character relations. -/
theorem properSums_coset (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F B : AddMonoidAlgebra K A} (h : Set.InjOn D (↑F.coeff.support : Set A))
    (hp : ProperSums F B) : ProperSums (coset D c F) (coset D c B) := by
  classical
  intro J hJ hss
  let T := F.coeff.support.filter fun a => D a ∈ J
  have hJ' : J ⊂ F.coeff.support.image D := by simpa [coset_support D c F h] using hss
  have ht : T.Nonempty := by
    obtain ⟨j,hj⟩ := hJ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hJ'.subset hj)
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hj⟩⟩
  have hts : T ⊂ F.coeff.support := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,?_⟩
    intro e
    apply hJ'.not_ge
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp (e ▸ ha : a ∈ T)).2
  have hedge : keep F (fun a => a ∈ T) = keep F (fun a => D a ∈ J) := by
    ext a
    by_cases ha : a ∈ F.coeff.support
    · simp [keep_coeff,T,Finsupp.mem_support_iff.mp ha]
    simp [keep_coeff,T,Finsupp.notMem_support_iff.mp ha]
  let φ := (coset D c).toRingHom
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (hp T ht hts)
  refine Ideal.mem_radical_iff.mpr ⟨n,?_⟩
  have hh := Ideal.mem_map_of_mem φ hn
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow] at hh
  simpa only [φ,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hedge,coset_keep] using hh


theorem coset_directions (D : A →+ H) (c : Multiplicative A →* Kˣ)
    {F : AddMonoidAlgebra K A} (h : Set.InjOn D (↑F.coeff.support : Set A)) :
    supportDirections (coset D c F) = (supportDirections F).map D.toIntLinearMap := by
  unfold supportDirections
  rw [Submodule.map_span,coset_support D c F h]
  congr 1
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a-b,⟨a,ha,b,hb,rfl⟩,map_sub D a b⟩
  rintro ⟨z,⟨a,ha,b,hb,rfl⟩,rfl⟩
  exact ⟨D a,Finset.mem_image_of_mem _ ha,D b,Finset.mem_image_of_mem _ hb,(map_sub D a b).symm⟩

/-- The finite short-relation test gives collision-free images on the full
    exponent box, not just one fixed pair. -/
theorem no_short_injective {n : ℕ} (D : (Fin n → ℤ) →+ H) (M : ℤ)
    (short : ∀ a : Fin n → ℤ, D a = 0 → (∀ i, |a i| ≤ M) → a = 0)
    (box : Finset (Fin n → ℤ)) (hb : ∀ a ∈ box, ∀ i, 0 ≤ a i ∧ a i ≤ M) :
    Set.InjOn D (↑box : Set (Fin n → ℤ)) := by
  intro a ha b hB e
  apply sub_eq_zero.mp
  apply short _ (by rw [map_sub,e,sub_self])
  intro i
  change |a i - b i| ≤ M
  exact abs_le.mpr ⟨by linarith [(hb a ha i).1,(hb b hB i).2],
    by linarith [(hb a ha i).2,(hb b hB i).1]⟩

/-- Full algebraic *coset restriction* stage of the slab test. Checking the
    width and the proper-sum radical before restriction is enough; accidental
    relations outside the specified height bound are not excluded. -/
theorem slab_after_coset [CharZero K] {n r : ℕ} (D : (Fin n → ℤ) →+ (Fin r → ℤ))
    (c : Multiplicative (Fin n → ℤ) →* Kˣ) (M : ℤ)
    (short : ∀ a : Fin n → ℤ, D a = 0 → (∀ i, |a i| ≤ M) → a = 0)
    (box : Finset (Fin n → ℤ)) (bounds : ∀ a ∈ box, ∀ i, 0 ≤ a i ∧ a i ≤ M)
    {F B : LaurentRing K n} (hf : F ≠ 0) (hb : B ≠ 0)
    (sf : F.coeff.support ⊆ box) (sb : B.coeff.support ⊆ box)
    (wt : (Fin r → ℤ) →+ ℝ)
    (hw : (F.coeff.support.card - 1 : ℕ) * directionalWidth (wt.comp D) B <
      directionalWidth (wt.comp D) F)
    (hp : ProperSums F B) (hr : 2 ≤ Module.finrank ℤ ((supportDirections F).map D.toIntLinearMap)) :
    ∃ G : LaurentRing K r, Irreducible G ∧ G ∣ coset D c F ∧ ¬G ∣ coset D c B ∧
      ∀ (a : Fin r → ℤ) (b : K), ¬ Associated G (single a 1 - single 0 b) := by
  have hi := no_short_injective D M short box bounds
  have hF : Set.InjOn D (↑F.coeff.support : Set (Fin n → ℤ)) := hi.mono sf
  have hB : Set.InjOn D (↑B.coeff.support : Set (Fin n → ℤ)) := hi.mono sb
  apply slab_nonbinomial wt (coset_nonzero D c hf hF) (coset_nonzero D c hb hB) ?_
    (properSums_coset D c hF hp) (by rwa [coset_directions D c hF])
  rw [coset_width D c hf hF wt,coset_width D c hb hB wt,coset_card D c hF]
  exact hw

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
