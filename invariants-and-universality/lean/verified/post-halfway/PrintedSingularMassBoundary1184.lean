import PrintedSignedBoundaryValue1184

noncomputable section
open Set
open scoped InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- The actual order band of a set in a continuous dual, i.e. its double
disjoint complement. Nonnegative tests suffice after taking moduli. -/
def rkBoundaryGeneratedBand (A : Set (StrongDual ℝ Z)) : Set (StrongDual ℝ Z) :=
  {u | ∀ g≥0,(∀ e∈A, |e|⊓g=0)→|u|⊓g=0}

theorem rkBoundaryGeneratedBand_double_orth
    (A : Set (StrongDual ℝ Z)) (u : StrongDual ℝ Z) :
    u∈rkBoundaryGeneratedBand A ↔ ∀ g,(∀ e∈A, |e|⊓|g|=0)→|u|⊓|g|=0 := by
  constructor
  · intro h g hg
    exact h |g| (abs_nonneg _) hg
  · intro h g hg hd
    exact (abs_of_nonneg hg) ▸ h g (fun e he=>by simpa only [abs_of_nonneg hg] using hd e he)

theorem rkBoundaryGeneratedBand_mono
    {A B : Set (StrongDual ℝ Z)} (h : A⊆B) :
    rkBoundaryGeneratedBand A⊆rkBoundaryGeneratedBand B := by
  intro u hu g hg hB
  exact hu g hg fun e he=>hB e (h he)

theorem rkBoundaryGeneratedBand_sub_of_pos_le
    (A : Set (StrongDual ℝ Z)) {p q : StrongDual ℝ Z}
    (hp : 0≤p) (hpq : p≤|q|) (hq : q∈rkBoundaryGeneratedBand A) :
    p∈rkBoundaryGeneratedBand A := by
  intro g hg hA
  rw [abs_of_nonneg hp]
  exact le_antisymm ((inf_le_inf_right _ hpq).trans_eq (hq g hg hA)) (le_inf hp hg)

theorem rkBoundaryProjection_isLUB (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (v : StrongDual ℝ Z) (hv : 0≤v) :
    IsLUB (range fun n : ℕ=>v⊓n • τ) (rkBoundaryProjection τ hτ v hv) := by
  have he := (rkBoundaryProjection_spec τ hτ v hv).2.2.2.2
  refine ⟨?_,?_⟩
  · rintro _ ⟨n,rfl⟩ x hx
    rw [he x hx]
    exact le_csSup (⟨v x,by
      rintro _ ⟨m,rfl⟩
      exact rkDual_le_iff.mp inf_le_left hx⟩) (mem_range_self n)
  · intro q hq x hx
    rw [he x hx]
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    exact rkDual_le_iff.mp (hq (mem_range_self n)) hx

/-- The same positive principal controllers control the boundary and its
weak-star compact convex body, with the original signed dual order. -/
theorem printed_same_principal_controls_11_8_4 [CompleteSpace Z] [PosSMulMono ℝ Z]
    (K D : Set (StrongDual ℝ Z))
    (hc : IsCompact (StrongDual.toWeakDual '' K))
    (hKD : D⊆K) (hD : ∀ x : Z,∃ e∈D,∀ u∈K,u x≤e x)
    (τ : StrongDual ℝ Z) (hτ : 0≤τ) :
    K⊆rkPrincipalBand τ ↔ D⊆rkPrincipalBand τ := by
  refine ⟨fun h e he=>h (hKD he),?_⟩
  intro h u hu
  obtain ⟨M,hM,hB⟩ := rkBoundary_weakStar_normBound K hc
  apply (rkBoundarySingular_eq_zero_iff τ hτ u).mp
  refine le_antisymm ?_ (rkBoundarySingular_nonneg τ hτ u)
  intro x hx
  rw [show (0 : StrongDual ℝ Z) x=0 from rfl]
  apply rkBoundary_singular_value_le K D hKD hD M hM hB τ hτ x hx _ hu
  intro e he
  have hz := (rkBoundarySingular_eq_zero_iff τ hτ e).mpr (h he)
  rw [hz]
  exact le_rfl

/-- Restrict a controller to the actual generated band without losing
control. This works for arbitrary families, not only countable ones. -/
theorem rkBoundary_controller_inside_own_band
    (D : Set (StrongDual ℝ Z)) (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (hD : D⊆rkPrincipalBand τ) :
    ∃ t : StrongDual ℝ Z, 0≤t ∧ t≤τ ∧ t∈rkBoundaryGeneratedBand D ∧ D⊆rkPrincipalBand t := by
  let S : Set (StrongDual ℝ Z) :=
    {t | 0≤t ∧ t≤τ ∧ t∈rkBoundaryGeneratedBand D}
  have hne : S.Nonempty := ⟨0,le_rfl,hτ,by
    intro g hg _
    simp only [abs_zero,inf_eq_left.mpr hg]⟩
  have hB : τ∈upperBounds S := fun _ ht=>ht.2.1
  have hpos : ∀ s∈S,0≤s := fun _ hs=>hs.1
  have hdir : DirectedOn (·≤·) S := by
    intro a ha b hb
    refine ⟨a⊔b,⟨ha.1.trans le_sup_left,sup_le ha.2.1 hb.2.1,?_⟩,le_sup_left,le_sup_right⟩
    intro g hg hG
    have hp : 0≤a⊔b := ha.1.trans le_sup_left
    have hOn : g⊓(a+b)=0 := rk_inf_add_eq_zero hg ha.1 hb.1
      (by simpa only [inf_comm,abs_of_nonneg ha.1] using ha.2.2 g hg hG)
      (by simpa only [inf_comm,abs_of_nonneg hb.1] using hb.2.2 g hg hG)
    rw [abs_of_nonneg hp]
    exact le_antisymm ((inf_le_inf_right _ (sup_le
      (le_add_of_nonneg_right hb.1) (le_add_of_nonneg_left ha.1))).trans_eq
      (inf_comm g (a+b) ▸ hOn)) (le_inf hp hg)
  obtain ⟨t,ht,hL,hE⟩ := rk_directed_sup_positiveDual S hne hpos hdir hB
  refine ⟨t,ht,hL.2 hB,?_,?_⟩
  · intro g hg hG
    rw [abs_of_nonneg ht,inf_comm]
    refine rk_directed_sup_disjoint S hne hg ht ?_ hL hE
    intro f hf
    exact ⟨hf.1,by simpa only [abs_of_nonneg hf.1,inf_comm] using hf.2.2 g hg hG⟩
  · intro e he g hg htg
    let v := |e|
    have hv : 0≤v := abs_nonneg _
    have hvp : v=rkBoundaryProjection τ hτ v hv :=
      sub_eq_zero.mp ((rkBoundarySingular_eq_zero_iff τ hτ e).mpr (hD he))
    let T (n : ℕ) := v⊓n • τ
    have hT (n : ℕ) : 0≤T n := le_inf hv (nsmul_nonneg hτ _)
    have hcut (n : ℕ) : g⊓T n=0 := by
      let m : ℝ := (n+1:ℕ)
      let d : ℝ := m⁻¹
      have hm : 0<m := by dsimp [m]; positivity
      have hm1 : 1≤m := by dsimp [m]; norm_num
      have hd : 0<d := inv_pos.mpr hm
      have hd1 : d≤1 := inv_le_one_of_one_le₀ hm1
      have hdT : 0≤d • T n := smul_nonneg hd.le (hT n)
      have hsτ : d • T n≤τ := by
        calc
          d • T n ≤ d • ((n+1) • τ) := smul_le_smul_of_nonneg_left
            (inf_le_right.trans (nsmul_le_nsmul_left hτ (Nat.le_succ n))) hd.le
          _ = τ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ (n+1) τ]
            change d • (m • τ)=τ
            rw [smul_smul,inv_mul_cancel₀ hm.ne',one_smul]
      have hsD : d • T n∈rkBoundaryGeneratedBand D := by
        refine rkBoundaryGeneratedBand_sub_of_pos_le D hdT (q:=e) ?_ (fun g₁ _ hG=>hG e (show e∈D from he))
        exact (rk_smul_scalar_mono hd1 (hT n)).trans_eq (one_smul ℝ _)
          |>.trans inf_le_left
      have hst : d • T n≤t := hL.1 (show d • T n∈S from ⟨hdT,hsτ,hsD⟩)
      apply rk_inf_eq_zero_of_smul_inf_eq_zero hg (hT n) d hd
      exact (le_antisymm ((inf_le_inf_left _ hst).trans_eq (inf_comm t g ▸ htg))
        (le_inf hg hdT))
    have hLT : IsLUB (range T) v := by
      rw [hvp]
      exact rkBoundaryProjection_isLUB τ hτ v hv
    have hET (x : Z) (hx : 0≤x) : v x=rkConeEvalSup (range T) x := by
      rw [show v x=rkBoundaryProjection τ hτ v hv x from congrArg (fun z : StrongDual ℝ Z=>z x) hvp,
        (rkBoundaryProjection_spec τ hτ v hv).2.2.2.2 x hx, rkConeEvalSup]
      congr 1
      ext y
      constructor
      · rintro ⟨n,h⟩
        exact ⟨T n,mem_range_self n,h⟩
      · rintro ⟨_,⟨n,rfl⟩,h⟩
        exact ⟨n,h⟩
    rw [show |e|⊓g=g⊓v from inf_comm _ _]
    apply rk_directed_sup_disjoint (range T) (range_nonempty _) hg hv _ hLT hET
    rintro _ ⟨n,rfl⟩
    exact ⟨hT n,hcut n⟩

/-- The generated bands agree whenever either side has principal control. -/
theorem printed_same_generated_bands_11_8_4 [CompleteSpace Z] [PosSMulMono ℝ Z]
    (K D : Set (StrongDual ℝ Z))
    (hc : IsCompact (StrongDual.toWeakDual '' K))
    (hKD : D⊆K) (hD : ∀ x : Z,∃ e∈D,∀ u∈K,u x≤e x)
    (hcontrol : ∃ τ : StrongDual ℝ Z,0≤τ ∧ D⊆rkPrincipalBand τ) :
    rkBoundaryGeneratedBand K=rkBoundaryGeneratedBand D := by
  obtain ⟨τ,hτ,hτD⟩ := hcontrol
  obtain ⟨t,ht,_,htD,hd⟩ := rkBoundary_controller_inside_own_band D τ hτ hτD
  have hK := (printed_same_principal_controls_11_8_4 K D hc hKD hD t ht).mpr hd
  refine subset_antisymm ?_ (rkBoundaryGeneratedBand_mono hKD)
  intro u hu g hg hG
  have htg : t⊓g=0 := by simpa only [abs_of_nonneg ht] using htD g hg hG
  exact hu g hg (fun e he=>hK he g hg htg)

/-- All three numbered clauses of the printed Singular mass theorem. -/
theorem printed_singular_mass_11_8_4 [CompleteSpace Z] [PosSMulMono ℝ Z]
    (K D : Set (StrongDual ℝ Z)) (hne : K.Nonempty)
    (hc : IsCompact (StrongDual.toWeakDual '' K)) (hconv : Convex ℝ K)
    (hKD : D⊆K) (hD : ∀ x : Z,∃ e∈D,∀ u∈K,u x≤e x) :
    (∀ (τ : StrongDual ℝ Z) (hτ : 0≤τ) (x : Z), 0≤x →
      sSup ((fun u=>rkBoundarySingular τ hτ u x) '' K)=
      sSup ((fun e=>rkBoundarySingular τ hτ e x) '' D)) ∧
    (∀ τ : StrongDual ℝ Z,0≤τ→(K⊆rkPrincipalBand τ ↔ D⊆rkPrincipalBand τ)) ∧
    ((∃ τ : StrongDual ℝ Z,0≤τ ∧ D⊆rkPrincipalBand τ) →
      rkBoundaryGeneratedBand K=rkBoundaryGeneratedBand D) :=
  ⟨fun τ hτ x hx=>printed_singular_mass_value_11_8_4 K D hne hc hconv hKD hD τ hτ x hx,
   printed_same_principal_controls_11_8_4 K D hc hKD hD,
   printed_same_generated_bands_11_8_4 K D hc hKD hD⟩

#print axioms rkBoundaryGeneratedBand_double_orth
#print axioms printed_singular_mass_11_8_4
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end
