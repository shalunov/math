module
public import RelativeModelGate14

@[expose] public section
noncomputable section
open Set Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ}
    {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem generic_nonzero (hq : Generic V q) {f : Point n → ℂ} (hf : ∀ p ∈ V, f p ≠ 0) : q f ≠ 0 := by
  intro he
  have h := q_zero hq (f := f*f⁻¹) (g := 1) (fun p hp => mul_inv_cancel₀ (hf p hp))
  simp [he] at h

theorem generic_zpow (hq : Generic V q) (f : Point n → ℂ) (hf : ∀ p ∈ V, f p ≠ 0) (j : ℤ) :
    q (fun p => f p ^ j) = (q f)^j := by
  have inv : q (fun p => (f p)⁻¹) = (q f)⁻¹ := by
    apply (mul_right_inj' (generic_nonzero hq hf)).mp
    rw [mul_inv_cancel₀ (generic_nonzero hq hf),← map_mul]
    exact (q_zero hq (g := 1) (fun p hp => mul_inv_cancel₀ (hf p hp))).trans (map_one q)
  cases j with
  | ofNat j =>
    change q (fun p => f p ^ (j:ℤ)) = (q f)^(j:ℤ)
    simp only [zpow_natCast]
    exact map_pow q f j
  | negSucc j =>
    simp only [zpow_negSucc,← inv_pow]
    exact (map_pow q (fun p => (f p)⁻¹) (j+1)).trans (congrArg (fun x : K => x^(j+1)) inv)

theorem generic_row (hq : Generic V q) (t : Fin m → Point n → ℂ)
    (h : ∀ i p, p ∈ V → t i p ≠ 0) (a : Row m) :
    q (fun p => ∏ i, (t i p)^(a i)) = ∏ i, (q (t i))^(a i) := by
  rw [show (fun p => ∏ i, (t i p)^(a i)) = ∏ i, (fun p => (t i p)^(a i)) by ext p; simp,
    map_prod]
  exact Finset.prod_congr rfl fun i _ => generic_zpow hq _ (h i) _

abbrev totalField (q : (Point n → ℂ) →ₐ[ℂ] K) := IntermediateField.adjoin ℂ (ran q coords)
def genericCoord (q : (Point n → ℂ) →ₐ[ℂ] K) (i : Coord n) : totalField q :=
  ⟨q (fun p => coords p i),IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩⟩
def genericMon (q : (Point n → ℂ) →ₐ[ℂ] K) (a : Row n) : totalField q :=
  ∏ i, (genericCoord q (.inr i))^(a i)
theorem genericMon_val (hq : Generic V q) (hc : ClosedG V) (a : Row n) :
    (genericMon q a : K) = q (fun p => chi a p.2) := by
  change (totalField q).val (∏ i, (genericCoord q (.inr i))^(a i)) = _
  rw [map_prod]
  simp only [map_zpow₀]
  exact
    (generic_row hq (fun i p => p.2 i) (fun i p hp => hc.1 p hp i) a).symm

def slowTuple (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) : Fin n ⊕ Fin k → totalField q :=
  Sum.elim (fun i => genericCoord q (.inl i)) (fun i => genericMon q (A i))
abbrev slowField (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :=
  IntermediateField.adjoin ℂ (range (slowTuple q A))
theorem slowTuple_val (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (i : Fin n ⊕ Fin k) :
    (slowTuple q A i : K) = q (fun p => EAC.joint A p i) := by
  cases i with
  | inl j => rfl
  | inr j => exact genericMon_val hq hc _

/-- Transcendence degree of an actual coordinate field, including the reverse
    bound from an algebraic-matroid basis, not just an upper dimension bound. -/
theorem degree_eq_rank (s : Set K) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ s) = (geom K).cRk s := by
  apply le_antisymm (degree_bound s)
  obtain ⟨B,hB⟩ := (geom K).exists_isBasis s (by simp [geom,AlgebraicIndependent.matroid_e])
  let z : B → IntermediateField.adjoin ℂ s := fun b => ⟨b.val,IntermediateField.subset_adjoin ℂ _ (hB.subset b.property)⟩
  have h : AlgebraicIndependent ℂ z := AlgebraicIndependent.of_comp
    (IntermediateField.adjoin ℂ s).val (show AlgebraicIndependent ℂ ((↑) : B → K) from hB.indep)
  rw [← hB.cardinalMk_eq_cRk]
  exact h.cardinalMk_le_trdeg

theorem totalField_degree (hq : Generic V q) (hc : ClosedG V) (fold : Fold V) :
    Algebra.trdeg ℂ (totalField q) = n := by
  rw [degree_eq_rank]
  exact le_antisymm (rank_bound hq fold.2) (rank_low hc hq
    (fun i => ⟨_,_,Poly.x i,Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩) fold.1)

theorem slowField_degree (hq : Generic V q) (hc : ClosedG V) (A : Rows k n)
    (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2)) :
    Algebra.trdeg ℂ (slowField q A) = (k+1:ℕ) := by
  have eq : (totalField q).val '' range (slowTuple q A) = ran q (EAC.joint A) := by
    rw [← range_comp]
    exact congrArg range (funext (slowTuple_val hq hc A))
  have rank := degree_eq_rank (K := totalField q) (range (slowTuple q A))
  have same : (geom (totalField q)).cRk (range (slowTuple q A)) =
      (geom K).cRk ((totalField q).val '' range (slowTuple q A)) := by
    let U := range (slowTuple q A)
    obtain ⟨B,hB⟩ := (geom (totalField q)).exists_isBasis U (by simp [geom,AlgebraicIndependent.matroid_e])
    obtain ⟨D,hD⟩ := (geom K).exists_isBasis ((totalField q).val '' U) (by simp [geom,AlgebraicIndependent.matroid_e])
    apply le_antisymm
    · let z : B → K := (totalField q).val ∘ ((↑) : B → totalField q)
      have hz : AlgebraicIndependent ℂ z := (show AlgebraicIndependent ℂ ((↑) : B → totalField q) from hB.indep).map' Subtype.val_injective
      have indep : (geom K).Indep (range z) := hz.to_subtype_range
      have hv := indep.cardinalMk_le_cRk_of_subset (show range z ⊆ (totalField q).val '' U by
        rintro _ ⟨b,rfl⟩; exact ⟨b.val,hB.subset b.property,rfl⟩)
      rwa [mk_range_eq _ hz.injective,hB.cardinalMk_eq_cRk] at hv
    · choose z hz he using fun d : D => hD.subset d.property
      have alg := (show AlgebraicIndependent ℂ ((↑) : D → K) from hD.indep)
      have hz' : AlgebraicIndependent ℂ z := AlgebraicIndependent.of_comp (totalField q).val (by
        simpa only [Function.comp_def,he] using alg)
      have indep : (geom (totalField q)).Indep (range z) := hz'.to_subtype_range
      have hv := indep.cardinalMk_le_cRk_of_subset (show range z ⊆ U by
        rintro _ ⟨d,rfl⟩; exact hz d)
      rwa [mk_range_eq _ hz'.injective,hD.cardinalMk_eq_cRk] at hv
  rw [rank,same,eq]
  exact le_antisymm (rank_bound hq hi) (by rw [ran_joint]; exact joint_low hc hq lo)

end EAC.ResultI.Count.HP.Path.Relative
end
