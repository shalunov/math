module
public import RelativeGlobalComparison14

@[expose] public section
noncomputable section
open Set Cardinal Matrix
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

def slowInclusion (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) : slowField q A →ₐ[ℂ] K :=
  (totalField q).val.comp (slowField q A).val

def slowLin (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (a : Row n) : slowField q A :=
  ∑ j, (a j : slowField q A) * slowValue q A (.inl j)

theorem slowLin_value (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (a : Row n) :
    slowInclusion q A (slowLin q A a) = q (fun p => lin a p.1) := by
  have e : (fun p : Point n => lin a p.1) = ∑ j, algebraMap ℂ (Point n → ℂ) (a j) * fun p => p.1 j := by
    funext p; rw [Finset.sum_apply]; rfl
  simp only [e,slowLin,map_sum,map_mul,map_intCast]
  rfl

def baseTuple (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) : Coord k → slowField q A :=
  Sum.elim (fun i => slowLin q A (A i)) (fun i => slowValue q A (.inr i))

abbrev baseAffine (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :=
  Algebra.adjoin ℂ (range (baseTuple q A))

theorem baseTuple_value (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (i : Coord k) :
    slowInclusion q A (baseTuple q A i) = q (fun p => block A p i) := by
  cases i with
  | inl i => exact slowLin_value q A _
  | inr i => exact genericMon_val hq hc _

def baseEquiv (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) :
    baseAffine q A ≃ₐ[ℂ] Algebra.adjoin ℂ (ran q (block A)) :=
  ((baseAffine q A).equivMapOfInjective (slowInclusion q A) (slowInclusion q A).injective).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [AlgHom.map_adjoin,← range_comp]
      exact congrArg (fun f : Coord k → K => Algebra.adjoin ℂ (range f)) (funext (baseTuple_value hq hc A))))

theorem baseEquiv_val (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (b : baseAffine q A) :
    (baseEquiv hq hc A b).val = slowInclusion q A b.val := rfl

theorem baseAffine_degree (hq : Generic V q) (hV : Surface V) (A : Rows k n) (mx : Maximal V A) :
    Algebra.trdeg ℂ (baseAffine q A) = k := by
  let e := baseEquiv hq hV.1.1 A
  let s := ran q (block A)
  have eq : Algebra.trdeg ℂ (baseAffine q A) = Algebra.trdeg ℂ (Algebra.adjoin ℂ s) :=
    le_antisymm (trdeg_le_of_injective e.toAlgHom e.injective) (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  rw [eq]
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (Algebra.adjoin ℂ s)
  have hb' := hb.algebraMap_comp (A := IntermediateField.adjoin ℂ s)
  rw [← hb.cardinalMk_eq_trdeg,hb'.cardinalMk_eq_trdeg,degree_eq_rank]
  have ht := mx.1
  exact le_antisymm (rank_bound hq ht.2.2.2.2) (rank_low hV.1.1 hq (fun i => clear_pair A (Poly.x i))
    (hV.1.2.2.2 k ht.1 ht.2.1.le A ht.2.2.1))

theorem slowLin_transcendental (hq : Generic V q) (hV : Surface V) (A : Rows k n) (mx : Maximal V A)
    (B : Rows n k) (C : Rows m n) (D : Rows n m) (dims : k+m=n) (split : B*A+D*C=1)
    (lo : AtLeast V (EAC.joint A) (k+1)) (a : Row m) (ha : a ≠ 0) :
    Transcendental (baseAffine q A) (slowLin q A (a ᵥ* C)) := by
  let J := IntermediateField.adjoin ℂ (ran q (block A))
  let e := baseEquiv hq hV.1.1 A
  let f := (IsScalarTower.toAlgHom ℂ (Algebra.adjoin ℂ (ran q (block A))) J).comp e.toAlgHom
  let g := slowInclusion q A
  apply Transcendental.of_ringHom_of_comp_eq (f := f.toRingHom) (g := g.toRingHom)
  · change Transcendental J (slowInclusion q A (slowLin q A _))
    rw [slowLin_value]
    have eq : (fun p : Point n => lin (a ᵥ* C) p.1) =
        (fun p => lin a (addMap C p.1)) := funext fun p => congrFun (add_comp ((fun _ : Fin 1 => a) : Rows 1 m) C p.1) 0
    rw [eq]
    exact fast_row_transcendental hq hV A mx B C D dims split lo a ha
  · intro x y h
    exact e.injective ((FaithfulSMul.algebraMap_injective _ J) h)
  · ext x; rfl

end EAC.ResultI.Count.HP.Path.Relative
end
