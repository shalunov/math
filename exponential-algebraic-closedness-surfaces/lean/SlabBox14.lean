module
public import SlabBinomial14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K A : Type*} [Field K] [AddCommGroup A]

/-- Images of the box monomials in the coordinate ring of the excluded locus. -/
def boxSpace (I : Ideal (AddMonoidAlgebra K A)) (box : Finset A) :
    Submodule K (AddMonoidAlgebra K A ⧸ I) :=
  Submodule.span K ((fun a => (Ideal.Quotient.mkₐ K I) (single a (1:K))) '' (↑box : Set A))

theorem boxSpace_finite (I : Ideal (AddMonoidAlgebra K A)) (box : Finset A) :
    Module.Finite K (boxSpace I box) := Module.Finite.iff_fg.mpr
      (Submodule.fg_span (box.finite_toSet.image _))

/-- Strictly more exponents than the dimension modulo I give a nonzero
    Laurent polynomial in I supported on those exact exponents. No bound on
    the dimension of the entire coordinate ring is needed. -/
theorem in_ideal_of_many (I : Ideal (AddMonoidAlgebra K A)) (box J : Finset A)
    (hsub : J ⊆ box) (hd : Module.finrank K (boxSpace I box) < J.card) :
    ∃ B ∈ I, B ≠ 0 ∧ B.coeff.support ⊆ J := by
  classical
  let S := boxSpace I box
  let _ : Module.Finite K S := boxSpace_finite I box
  let q := Ideal.Quotient.mkₐ K I
  let v (i : J) : S := ⟨q (single i.val 1),Submodule.subset_span ⟨i.val,hsub i.property,rfl⟩⟩
  have dep : ¬LinearIndependent K v := by
    intro h
    exact hd.not_ge (by simpa using h.fintype_card_le_finrank)
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  let B : AddMonoidAlgebra K A := ∑ i : J, c i • single i.val (1 : K)
  have hin : B ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q B = 0
    dsimp only [B]
    rw [map_sum]
    simp_rw [map_smul]
    simpa [v] using congrArg Subtype.val hc
  refine ⟨B,hin,?_,?_⟩
  · intro hz
    have hh : LinearIndependent K (fun i : J => (single i.val (1 : K) : AddMonoidAlgebra K A)) :=
      ((basis A K).linearIndependent.comp _ Subtype.val_injective)
    exact hj (Fintype.linearIndependent_iff.mp hh c hz j)
  intro a ha
  by_contra hn
  apply Finsupp.mem_support_iff.mp ha
  simp only [B,coeff_sum,Finsupp.finsetSum_apply,smul_single,smul_eq_mul,mul_one,
    coeff_single,Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hia : i.val ≠ a := fun e => hn (e ▸ i.property)
  simp [hia]

/-- The choices can be made once for the entire finite box, before a direction,
    coset or point of the specialization base is chosen. -/
theorem witnesses_before_directions (I : Ideal (AddMonoidAlgebra K A)) (box : Finset A) :
    ∃ B : Finset A → AddMonoidAlgebra K A, ∀ J ⊆ box,
      Module.finrank K (boxSpace I box) < J.card →
        B J ∈ I ∧ B J ≠ 0 ∧ (B J).coeff.support ⊆ J := by
  classical
  have h (J : Finset A) : ∃ b : AddMonoidAlgebra K A, J ⊆ box →
      Module.finrank K (boxSpace I box) < J.card → b ∈ I ∧ b ≠ 0 ∧ b.coeff.support ⊆ J := by
    by_cases hJ : J ⊆ box ∧ Module.finrank K (boxSpace I box) < J.card
    · obtain ⟨b,hb,hne,hsub⟩ := in_ideal_of_many I box J hJ.1 hJ.2
      exact ⟨b,fun _ _ => ⟨hb,hne,hsub⟩⟩
    exact ⟨0,fun hs hd => (hJ ⟨hs,hd⟩).elim⟩
  choose B hB using h
  exact ⟨B,hB⟩

theorem width_of_interval (wt : A →+ ℝ) {B : AddMonoidAlgebra K A} (hB : B ≠ 0)
    {l u : ℝ} (hab : ∀ x ∈ B.coeff.support, l ≤ wt x ∧ wt x ≤ u) :
    directionalWidth wt B ≤ u-l := by
  obtain ⟨a,ha,he⟩ := attain_topWeight wt hB
  obtain ⟨b,hb,he'⟩ := attain_topWeight (-wt) hB
  change -(wt b) = _ at he'
  have h1 := (hab a ha).2
  have h2 := (hab b hb).1
  unfold directionalWidth
  linarith


/-- Real-valued weights on any finite box, with closed upper endpoint.
    Quantizing by floor costs one extra bin so ties or lattice endpoints cause no loss. -/
theorem dense_slab (box : Finset A) (wt : A →+ ℝ) (l ε : ℝ) (hε : 0 < ε)
    (L d : ℕ) (bounds : ∀ a ∈ box, l ≤ wt a ∧ wt a ≤ l + L*ε)
    (count : (L+1)*d < box.card) :
    ∃ J ⊆ box, d < J.card ∧ ∃ t : ℝ, ∀ a ∈ J, t ≤ wt a ∧ wt a ≤ t+ε := by
  classical
  let bucket (a : A) := ⌊(wt a-l)/ε⌋₊
  let bins := Finset.range (L+1)
  have hb (a : A) (ha : a ∈ box) : bucket a ∈ bins := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    apply (div_le_iff₀ hε).mpr
    linarith [(bounds a ha).2]
  have heavy : ∃ i ∈ bins, d < (box.filter fun a => bucket a = i).card := by
    by_contra! h
    have heq := Finset.card_eq_sum_card_fiberwise hb
    have hle := Finset.sum_le_sum h
    simp only [Finset.sum_const,smul_eq_mul] at hle
    have hc : bins.card = L+1 := Finset.card_range _
    rw [hc] at hle
    exact count.not_ge (heq.le.trans hle)
  obtain ⟨i,_,hi⟩ := heavy
  refine ⟨_,Finset.filter_subset ..,hi,l + i*ε,?_⟩
  intro a ha
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  have hpos : 0 ≤ (wt a-l)/ε := div_nonneg (sub_nonneg.mpr (bounds a ha).1) hε.le
  have low := Nat.floor_le hpos
  have high := Nat.lt_floor_add_one ((wt a-l)/ε)
  change ⌊(wt a-l)/ε⌋₊ = i at he
  rw [he] at low high
  have lo := (le_div_iff₀ hε).mp low
  have up := (div_lt_iff₀ hε).mp high
  constructor <;> linarith

/-- Choose the finite family first, then select a thin witness after the weight
    direction is specified. The size condition uses only the box and the
    dimension of its monomial images, not the dependence relation selected later. -/
theorem finite_uniform_avoidance (I : Ideal (AddMonoidAlgebra K A)) (box : Finset A) :
    ∃ B : Finset A → AddMonoidAlgebra K A,
      (∀ J ⊆ box, Module.finrank K (boxSpace I box) < J.card →
        B J ∈ I ∧ B J ≠ 0 ∧ (B J).coeff.support ⊆ J) ∧
      ∀ (wt : A →+ ℝ) (l ε : ℝ), 0 < ε → ∀ L : ℕ,
        (∀ a ∈ box, l ≤ wt a ∧ wt a ≤ l + L*ε) →
        (L+1)*Module.finrank K (boxSpace I box) < box.card →
        ∃ J ⊆ box, Module.finrank K (boxSpace I box) < J.card ∧
          B J ∈ I ∧ B J ≠ 0 ∧ directionalWidth wt (B J) ≤ ε := by
  obtain ⟨B,hB⟩ := witnesses_before_directions I box
  refine ⟨B,hB,?_⟩
  intro wt l ε hε L hb hcard
  obtain ⟨J,hJ,hsize,t,ht⟩ := dense_slab box wt l ε hε L _ hb hcard
  obtain ⟨hi,hn,hs⟩ := hB J hJ hsize
  have hw := width_of_interval wt hn (fun x hx => ht x (hs hx))
  exact ⟨J,hJ,hsize,hi,hn,by linarith⟩

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
