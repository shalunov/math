module
public import StrictGermFiberRank15

@[expose] public section
noncomputable section
open Set Cardinal Filter MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {W : Set (Point n)}

/-- Fraction fields of all prime quotients of a polynomial coordinate ring
    are generated as fields by the images of the original coordinates. -/
theorem fraction_generated_coords (J : Ideal (MvPolynomial (Fin n) ℂ)) [J.IsPrime] :
    let B := MvPolynomial (Fin n) ℂ ⧸ J
    let L := FractionRing B
    let f := (IsScalarTower.toAlgHom ℂ B L).comp (Ideal.Quotient.mkₐ ℂ J)
    let E := IntermediateField.adjoin ℂ (range (fun i => f (MvPolynomial.X i)))
    Function.Surjective E.val := by
  intro B L f E
  have mem (x : B) : algebraMap B L x ∈ E := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f P ∈ E
    induction P using MvPolynomial.induction_on with
    | C a => exact (f.commutes a) ▸ E.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact E.mul_mem hp (IntermediateField.subset_adjoin ℂ _ (mem_range_self i))
  intro x
  obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective B x
  exact ⟨⟨x,eq ▸ E.div_mem (mem a) (mem b)⟩,rfl⟩

/-- The algebraic functional dimension of every irreducible component of
    every parametric germ over the selected character fibre is bounded.
    This is a direct statement about the fraction field of the germ's
    prime coordinate quotient; no external dimension or chart assumption. -/
theorem actual_germ_component_dimension {ι : Type} [Countable ι] (hc : ClosedG W) (hir : Irred W)
    (upper : ¬ AtLeast W Prod.snd (d+1)) (Q : ι → MvPolynomial (Signals n) ℂ)
    (hn : ∀ i, ∃ p ∈ W, eval (signals p) (Q i) ≠ 0) :
    ∃ w ∈ W, (∀ i, eval (signals w) (Q i) ≠ 0) ∧
      ∀ k r (A : Rows k n), CharDim W A r →
      ∀ (T : Type) (μ : Filter T) (y : T → Point n),
      (∀ᶠ t in μ, y t ∈ W ∧ monMap A (y t).2 = monMap A w.2) →
      ∀ (J : Ideal (MvPolynomial (Fin n) ℂ)) [J.IsPrime], torusGermIdeal μ y ≤ J →
      Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ J)) ≤ (d-r:ℕ) := by
  obtain ⟨w,hw,hQ,all⟩ := simultaneous_character_germ_degree hc hir upper Q hn
  refine ⟨w,hw,hQ,?_⟩
  intro k r A rank T μ y germ J _ sub
  let B := MvPolynomial (Fin n) ℂ ⧸ J
  let L := FractionRing B
  let f := (IsScalarTower.toAlgHom ℂ B L).comp (Ideal.Quotient.mkₐ ℂ J)
  let z (i : Fin n) := f (MvPolynomial.X i)
  have eq : aeval (R := ℂ) z = f := MvPolynomial.algHom_ext fun i => aeval_X z i
  apply (trdeg_le_of_surjective _ (fraction_generated_coords J)).trans
  apply all k r A rank T μ y germ L z
  intro P hP
  change aeval z P = 0
  rw [eq]
  exact (congrArg (algebraMap B L) (show Ideal.Quotient.mk J P = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (sub hP))).trans (map_zero _)

end EAC.ResultI.StrictCone
end
