module
public import RelativePointLocus14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {L K : Type} [Field L] [Algebra ℂ L] [Field K] [Algebra L K]
    [Algebra ℂ K] [IsScalarTower ℂ L K] {n : ℕ}

theorem trdeg_of_rank_ceiling {k S : Type} [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    {d : ℕ} (h : ∀ (m : ℕ) (z : Fin m → S), AlgebraicIndependent k z → m ≤ d) :
    Algebra.trdeg k S ≤ d := by
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis k S
  rw [← hb.cardinalMk_eq_trdeg]
  by_contra! lt
  have hle : #(Fin (d+1)) ≤ #b := by simpa [Nat.cast_add,Nat.cast_one] using
    (Cardinal.natCast_add_one_le_iff.mpr lt)
  obtain ⟨e⟩ : Nonempty (Fin (d+1) ↪ b) := hle
  have := h _ _ (hb.1.comp e e.injective)
  omega

theorem polyAlgebra_X {k : Type*} [Field k] (i : Fin n) :
    polyAlgebra (X i : MvPolynomial (Fin n) k) = single (standardUnit i) 1 := by
  change polynomialIncl (single (Finsupp.single i 1) 1) = _
  rw [incl_single]
  congr 1
  ext j
  by_cases h : i = j <;> simp [exps,standardUnit,h]

theorem skip_standard (j : Fin (n+1)) (i : Fin n) :
    skipCoordinate j (standardUnit i) = standardUnit (j.succAbove i) := by
  ext k
  induction k using j.succAboveCases with
  | x => simp [skipCoordinate,standardUnit]
  | p k =>
    by_cases h : i = k <;> simp [skipCoordinate,standardUnit,h,(j.succAbove_right_injective).eq_iff]

omit [Algebra ℂ L] in
theorem hypersurface_coordinate_basis {F : LaurentRing L (n+1)} (hf : Irreducible F) :
    ∃ j : Fin (n+1), AlgebraicIndependent L (fun i : Fin n =>
        (Ideal.Quotient.mkₐ L (Ideal.span {F})) (single (standardUnit (j.succAbove i)) 1)) := by
  have ex : ∃ j, 0 < directionalWidth (coordWeight j) F := by
    by_contra! hn
    obtain ⟨a,c,hc,rfl⟩ := single_of_zero_width hf.ne_zero hn
    exact hf.not_isUnit (unit_single' a hc)
  obtain ⟨j,hj⟩ := ex
  refine ⟨j,?_⟩
  have H := ((MvPolynomial.algebraicIndependent_X (Fin n) L).map' polyAlgebra_inj).map'
    (skip_in_hypersurface hf.ne_zero j hj)
  simpa only [Function.comp_def,AlgHom.comp_apply,polyAlgebra_X,coset_single,MonoidHom.one_apply,
    Units.val_one,mul_one,skip_standard] using H

omit [Algebra ℂ L] [Algebra ℂ K] [IsScalarTower ℂ L K] in
theorem evaluate_row (φ : LaurentRing L n →ₐ[L] K) (a : Row n) :
    ∏ i, φ (single (standardUnit i) 1)^(a i) = φ (single a 1) := by
  classical
  let U := characterUnit φ
  have eq : (∏ i, U (.ofAdd (standardUnit i))^(a i)) = U (.ofAdd a) := by
    simp_rw [← map_zpow]
    rw [← map_prod]
    apply congrArg U
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_prod,toAdd_zpow,toAdd_ofAdd] using row_expand a
  simpa [U,characterUnit_val] using congrArg Units.val eq

/-- Field-valued point of the actual curve/hypersurface join: slow
    additive coordinates on the specialized curve and fast multiplicative
    coordinates of the selected Laurent component. -/
def joinedPoint (x : Fin n → L) (φ : LaurentRing L n →ₐ[L] K) : Coord n → K :=
  Sum.elim (algebraMap L K ∘ x) (fun i => φ (single (standardUnit i) 1))

omit [Algebra ℂ L] [Algebra ℂ K] [IsScalarTower ℂ L K] in
theorem joined_torus (x : Fin n → L) (φ : LaurentRing L n →ₐ[L] K) (i : Fin n) :
    joinedPoint x φ (.inr i) ≠ 0 :=
  ((unit_single' (K := L) (standardUnit i) one_ne_zero).map φ).ne_zero

theorem joined_free {G : LaurentRing L n} (hG : Irreducible G)
    (hnb : ∀ a t, ¬Associated G (single a 1 - single 0 t)) (x : Fin n → L)
    (hx : ∀ (a : Row n), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L c)
    (φ : LaurentRing L n →ₐ[L] K) (ker : ∀ P, φ P = 0 ↔ G ∣ P) : Free (pointLocus (joinedPoint x φ)) := by
  apply pointLocus_free (joined_torus x φ)
  · intro a ha c he
    apply hx a ha c
    apply (algebraMap L K).injective
    simpa only [map_sum,map_mul,map_intCast,← IsScalarTower.algebraMap_apply,joinedPoint,Sum.elim_inl,Function.comp_apply] using he
  intro a ha c he
  apply no_constant_character G hG hnb ha c
  apply (ker _).mp
  rw [map_sub,sub_eq_zero,← evaluate_row φ a]
  exact he.trans (by
    change algebraMap ℂ K c = φ (algebraMap L (LaurentRing L n) (algebraMap ℂ L c))
    rw [φ.commutes,← IsScalarTower.algebraMap_apply])

theorem joined_geometry {G : LaurentRing L (n+1)} (hG : Irreducible G)
    (hnb : 2 ≤ n+1 → ∀ a t, ¬Associated G (single a 1 - single 0 t)) (x : Fin (n+1) → L)
    (curve : Algebra.trdeg ℂ L ≤ 1)
    (hx : ∀ (a : Row (n+1)), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L c)
    (ψ : (LaurentRing L (n+1) ⧸ Ideal.span {G}) →ₐ[L] K) (hinj : Function.Injective ψ) :
    let z := joinedPoint x (ψ.comp (Ideal.Quotient.mkₐ L (Ideal.span {G})))
    ClosedG (pointLocus z) ∧ Irred (pointLocus z) ∧ Fold (pointLocus z) ∧
      AddDim (pointLocus z) 1 ∧ (2 ≤ n+1 → Free (pointLocus z)) := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing L (n+1)) := laurent_ufd
  let I := Ideal.span ({G} : Set (LaurentRing L (n+1)))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hG.ne_zero).mpr hG.prime
  let Q := LaurentRing L (n+1) ⧸ I
  let π := Ideal.Quotient.mkₐ L I
  let φ := ψ.comp π
  let z := joinedPoint x φ
  have hy := joined_torus x φ
  have ker (P : LaurentRing L (n+1)) : φ P = 0 ↔ G ∣ P := by
    change ψ (π P) = 0 ↔ _
    rw [← map_zero ψ,hinj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have xi : Transcendental ℂ (x 0) := by
    intro alg
    obtain ⟨c,hc⟩ := algebraic_constant alg
    have hrow : (standardUnit (0 : Fin (n+1))) ≠ 0 := fun h => by
      have z0 := congrFun h 0; simp [standardUnit] at z0
    apply hx _ hrow c
    simpa [standardUnit,Pi.single_apply] using hc.symm
  let one : Fin 1 → L := fun _ => x 0
  have hi : AlgebraicIndependent ℂ one := algebraicIndependent_unique_type_iff.mpr xi
  let s0 : Fin 1 ↪ Fin (n+1) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩
  have hiK := hi.map' (f := IsScalarTower.toAlgHom ℂ L K) ((algebraMap L K).injective)
  have ad1 : AtLeast (pointLocus z) Prod.fst 1 := by
    refine ⟨s0,(pointLocus_dominant hy (Sum.inl ∘ s0)).mpr hiK⟩
  have ad2 : ¬ AtLeast (pointLocus z) Prod.fst 2 := by
    rintro ⟨s,hs⟩
    have ind := (pointLocus_dominant hy (Sum.inl ∘ s)).mp hs
    have indL : AlgebraicIndependent ℂ (x ∘ s) :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℂ L K) ind
    have too : (2:Cardinal) ≤ 1 := (by simpa using indL.cardinalMk_le_trdeg : (2:Cardinal) ≤ _).trans curve
    norm_num at too
  obtain ⟨j,hj⟩ := hypersurface_coordinate_basis hG
  have hyK := hj.map' hinj
  have hlower := hi.sumElim_comp hyK
  let pick : (Fin n ⊕ Fin 1) ↪ Coord (n+1) :=
    { toFun := Sum.elim (fun i => Sum.inr (j.succAbove i)) (fun _ => Sum.inl 0)
      inj' := by
        rintro (i|i) (k|k) h <;> simp_all [j.succAbove_right_injective.eq_iff]
        exact Subsingleton.elim .. }
  let e : Fin (n+1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm
  have coordLow : AtLeast (pointLocus z) coords (n+1) := by
    let t := e.toEmbedding.trans pick
    refine ⟨t,(pointLocus_dominant hy t).mpr ?_⟩
    have eq : z ∘ t = (Sum.elim ((fun i => ψ (π (single (standardUnit (j.succAbove i)) 1))))
        (algebraMap L K ∘ one)) ∘ e := by
      funext i
      change z (pick (e i)) = _
      simp only [Function.comp_apply]
      cases e i <;> rfl
    rw [eq]
    exact hlower.comp e e.injective
  have qdim : Algebra.trdeg L Q ≤ n := trdeg_of_rank_ceiling (hypersurface_dimension hG).2
  have dim : Algebra.trdeg ℂ Q ≤ (n+1:ℕ) := by
    rw [← trdeg_add_eq ℂ L,Nat.cast_add,Nat.cast_one,add_comm (n:Cardinal)]
    exact add_le_add curve qdim
  have coordHigh : ¬ AtLeast (pointLocus z) coords (n+1+1) := by
    rintro ⟨s,hs⟩
    let base : Coord (n+1) → Q := Sum.elim (algebraMap L Q ∘ x)
      (fun i => π (single (standardUnit i) 1))
    have eq : z = ψ ∘ base := by
      funext i
      cases i with
      | inl j => exact (ψ.commutes _).symm
      | inr j => rfl
    have ind := (pointLocus_dominant hy s).mp hs
    change AlgebraicIndependent ℂ (z ∘ s) at ind
    rw [eq] at ind
    have iq : AlgebraicIndependent ℂ (base ∘ s) := AlgebraicIndependent.of_comp (ψ.restrictScalars ℂ) ind
    have back : ((n+1+1:ℕ):Cardinal) ≤ (n+1:ℕ) := (by simpa using iq.cardinalMk_le_trdeg :
        ((n+1+1:ℕ):Cardinal) ≤ _).trans dim
    exact (by exact_mod_cast (Nat.not_succ_le_self (n+1)) : ¬ ((n+1+1:ℕ):Cardinal) ≤ (n+1:ℕ)) back
  exact ⟨pointLocus_closed _,pointLocus_irred hy,⟨coordLow,coordHigh⟩,⟨ad1,ad2⟩,
    fun h => joined_free hG (hnb h) x hx φ ker⟩

end EAC.ResultI.Count.HP.Path.Relative
end
