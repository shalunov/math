module
public import RelativeGenericField14

@[expose] public section
noncomputable section
open Set Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m r : ℕ}
    {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem genericMon_ne (hq : Generic V q) (hc : ClosedG V) (a : Row n) : genericMon q a ≠ 0 := by
  intro h
  have hz : (genericMon q a : K) = 0 := congrArg Subtype.val h
  rw [genericMon_val hq hc] at hz
  exact generic_nonzero hq (fun p hp => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hc.1 p hp i)) hz

def rowEvaluation {T : Type} [Field T] (z : Fin m → T) (hn : ∀ i, z i ≠ 0) :
    Multiplicative (Row m) →* T where
  toFun a := ∏ i, (z i)^(a.toAdd i)
  map_one' := by simp
  map_mul' a b := by
    change (∏ i, (z i)^(a.toAdd i + b.toAdd i)) = _
    simp [zpow_add₀ (hn _),Finset.prod_mul_distrib]

def relativeEval (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (C : Rows m n) :
    LaurentRing (slowField q A) m →ₐ[slowField q A] totalField q :=
  AddMonoidAlgebra.lift _ _ _ (rowEvaluation (fun j => genericMon q (C j)) (fun _ => genericMon_ne hq hc _))

def slowValue (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (i : Fin n ⊕ Fin k) : slowField q A :=
  ⟨slowTuple q A i,IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩⟩

def inverseCoordinates (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (B : Rows n k)
    (D : Rows n m) : Coord n → LaurentRing (slowField q A) m :=
  Sum.elim (fun i => algebraMap _ _ (slowValue q A (.inl i)))
    (fun i => single (D i) (∏ j, (slowValue q A (.inr j))^(B i j)))

theorem genericMon_comp (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (B : Rows r k) (i : Fin r) :
    genericMon q ((B*A) i) = ∏ j, (genericMon q (A j))^(B i j) := by
  apply (totalField q).val.injective
  rw [map_prod]
  simp only [map_zpow₀]
  change (genericMon q ((B*A) i) : K) = ∏ j, (genericMon q (A j) : K)^(B i j)
  simp only [genericMon_val hq hc]
  rw [← generic_row hq (fun j p => chi (A j) p.2) (fun j p hp => mon_torus A (hc.1 p hp) j)]
  apply q_zero hq
  intro p hp
  exact (congrFun (mon_comp B A (hc.1 p hp)) i)

theorem generic_split (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (B : Rows n k)
    (C : Rows m n) (D : Rows n m) (split : B*A+D*C=1) (i : Fin n) :
    genericCoord q (.inr i) = genericMon q ((B*A) i) * genericMon q ((D*C) i) := by
  apply (totalField q).val.injective
  rw [map_mul]
  change q (fun p => p.2 i) = (genericMon q ((B*A) i) : K) * (genericMon q ((D*C) i) : K)
  rw [genericMon_val hq hc,genericMon_val hq hc,← map_mul]
  apply q_zero hq
  intro p hp
  exact congrFun (show p.2 = monMap (B*A) p.2 * monMap (D*C) p.2 by
    rw [← mon_plus _ _ (hc.1 p hp),split,mon_one]) i

theorem inverseCoordinates_eq (hq : Generic V q) (hc : ClosedG V) (A : Rows k n) (B : Rows n k)
    (C : Rows m n) (D : Rows n m) (split : B*A+D*C=1) (i : Coord n) :
    relativeEval hq hc A C (inverseCoordinates q A B D i) = genericCoord q i := by
  cases i with
  | inl i => exact (relativeEval hq hc A C).commutes _
  | inr i =>
    simp only [inverseCoordinates,Sum.elim_inr,relativeEval,lift_single,
      Algebra.smul_def,map_prod,map_zpow₀]
    rw [generic_split hq hc A B C D split i,genericMon_comp hq hc A B,genericMon_comp hq hc C D]
    rfl

theorem laurent_trdeg_eq {L : Type} [Field L] (m : ℕ) : Algebra.trdeg L (LaurentRing L m) = m := by
  apply le_antisymm (trdeg_of_rank_ceiling (fun _ z => laurent_dim z))
  simpa using (((MvPolynomial.algebraicIndependent_X (Fin m) L).map' polyAlgebra_inj).cardinalMk_le_trdeg)

theorem laurent_tower {L : Type} [Field L] [Algebra ℂ L] (m : ℕ) :
    Algebra.trdeg ℂ (LaurentRing L m) = Algebra.trdeg ℂ L + m := by
  rw [← trdeg_add_eq ℂ L,laurent_trdeg_eq]

/-- The kernel for the *actual* generic relative torus in a saturated lattice
    splitting is principal and prime. Neither a generic equation nor a dimension
    statement about its relative fiber is assumed. -/
theorem generic_relative_equation (hq : Generic V q) (hc : ClosedG V) (fold : Fold V)
    (A : Rows k n) (B : Rows n k) (C : Rows m n) (D : Rows n m) (split : B*A+D*C=1)
    (hr : k+m=n) (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2)) :
    ∃ F : LaurentRing (slowField q A) m, Prime F ∧ ∀ G, relativeEval hq hc A C G = 0 ↔ F ∣ G := by
  classical
  let L := slowField q A
  let T := LaurentRing L m
  let _ : UniqueFactorizationMonoid T := laurent_ufd
  let φ := (relativeEval hq hc A C).restrictScalars ℂ
  have deg : Algebra.trdeg ℂ T = (n:Cardinal)+1 := by
    change Algebra.trdeg ℂ (LaurentRing (slowField q A) m) = _
    rw [laurent_tower,slowField_degree hq hc A lo hi]
    norm_cast
    omega
  obtain ⟨u,hu⟩ := fold.1
  have hI : AlgebraicIndependent ℂ (φ ∘ (inverseCoordinates q A B D ∘ u)) := by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun j => (totalField q).val (relativeEval hq hc A C (inverseCoordinates q A B D (u j))))
    simp only [inverseCoordinates_eq hq hc A B C D split]
    exact ind_coords hq hu
  apply single_equation φ _ hI deg.le
  intro h
  have hh := trdeg_le_of_injective φ h
  rw [deg,totalField_degree hq hc fold] at hh
  have : n+1≤n := by exact_mod_cast hh
  omega

end EAC.ResultI.Count.HP.Path.Relative
end
