module
public import RelativeTransfer14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {L K : Type} [Field L] [Algebra ℂ L] [Field K] [Algebra L K]
    [Algebra ℂ K] [IsScalarTower ℂ L K] {n r k : ℕ}

/-- The restored original-coordinate functions in the actual relative Laurent
    algebra over the function field of the chosen curve. -/
def restoreModel (D : Rows n r) (b : Vec n) (x : Fin r → L) : Coord n → LaurentRing L r :=
  Sum.elim (fun i => algebraMap L _ (algebraMap ℂ L (b i) + ∑ j, (D i j : L)*x j))
    (fun i => single (D i) (algebraMap ℂ L (Complex.exp (b i))))

theorem evaluate_restoreModel (D : Rows n r) (b : Vec n) (x : Fin r → L)
    (φ : LaurentRing L r →ₐ[L] K) (P : MvPolynomial (Coord n) ℂ) :
    φ (aeval (restoreModel D b x) P) = aeval (fieldRestore D b (joinedPoint x φ)) P := by
  change φ.restrictScalars ℂ (aeval (restoreModel D b x) P) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  cases i with
  | inl i =>
    change φ (algebraMap L _ _) = _
    rw [φ.commutes]
    simp only [map_add,map_sum,map_mul,map_intCast,← IsScalarTower.algebraMap_apply,
      fieldRestore,joinedPoint,Sum.elim_inl,Function.comp_apply]
  | inr i =>
    change φ (single (D i) _) = _
    have e (a : Row r) (c : L) : (single a c : LaurentRing L r) = c • single a (1:L) := by simp
    rw [e,map_smul,Algebra.smul_def,← IsScalarTower.algebraMap_apply,← evaluate_row φ]
    rfl

/-- A selected generic factor delivers the literal parent survivor, including
    the restored principal open. No irreducible complex component, closedness,
    dimension, freeness, or quotient realization is an extra hypothesis. -/
theorem split_of_factor {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) (u : Vec k)
    (D : Rows n (r+1)) (S : Rows (r+1) n) (b : Vec n)
    (hs : S*D = 1) (hb : addMap S b = 0) (hd : r+1 ≤ n-k)
    (P : MvPolynomial (Coord n) ℂ) (x : Fin (r+1) → L)
    (curve : Algebra.trdeg ℂ L ≤ 1)
    (free : ∀ a : Row (r+1), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L c)
    (G : LaurentRing L (r+1)) (hG : Irreducible G)
    (hnb : 2 ≤ r+1 → ∀ a t, ¬ Associated G (single a 1 - single 0 t))
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ,
      (∀ p ∈ above V A (graph u), eval (coords p) Q = 0) → G ∣ aeval (restoreModel D b x) Q)
    (ne : ¬ G ∣ aeval (restoreModel D b x) P) :
    SplitSurvivor V A (fun t => eval t P) u := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing L (r+1)) := laurent_ufd
  let I := Ideal.span ({G} : Set (LaurentRing L (r+1)))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hG.ne_zero).mpr hG.prime
  let Q := LaurentRing L (r+1) ⧸ I
  let T := FractionRing Q
  let ψ : Q →ₐ[L] T := IsScalarTower.toAlgHom L Q T
  have hinj : Function.Injective ψ := IsFractionRing.injective Q T
  let π := Ideal.Quotient.mkₐ L I
  let φ := ψ.comp π
  let z := joinedPoint x φ
  have H := joined_geometry hG hnb x curve free ψ hinj
  obtain ⟨cl,ir,fold,add,fr⟩ := H
  refine ⟨r+1,Nat.zero_lt_succ _,hd,pointLocus z,cl,ir,fold,add,fr,S,D,b,hs,hb,?_⟩
  refine restored_principal hc A u D b (joined_torus x φ) P ?_ ?_
  have ker (B : LaurentRing L (r+1)) : φ B = 0 ↔ G ∣ B := by
    change ψ (π B) = 0 ↔ _
    rw [← map_zero ψ,hinj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  · intro B hB
    rw [← evaluate_restoreModel D b x φ B]
    exact (ker _).mpr (eqs B hB)
  · rw [← evaluate_restoreModel D b x φ P]
    intro he
    exact ne (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (hinj (he.trans (map_zero ψ).symm))))

/-- Algebraic data sufficient *before* factor selection. The uniform slab theorem
    supplies the factor independently of the restored fiber equations. -/
theorem split_of_slab {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) (u : Vec k)
    (D : Rows n (r+1)) (S : Rows (r+1) n) (b : Vec n)
    (hs : S*D = 1) (hb : addMap S b = 0) (hd : r+1 ≤ n-k)
    (P : MvPolynomial (Coord n) ℂ) (x : Fin (r+1) → L)
    (curve : Algebra.trdeg ℂ L ≤ 1)
    (free : ∀ a : Row (r+1), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L c)
    (F E : LaurentRing L (r+1))
    (slab : ∃ G : LaurentRing L (r+1), Irreducible G ∧ G ∣ F ∧ ¬G ∣ E ∧
      (2 ≤ r+1 → ∀ a t, ¬ Associated G (single a 1 - single 0 t)))
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ,
      (∀ p ∈ above V A (graph u), eval (coords p) Q = 0) → F ∣ aeval (restoreModel D b x) Q)
    (openMatch : aeval (restoreModel D b x) P ∣ E) :
    SplitSurvivor V A (fun t => eval t P) u := by
  obtain ⟨G,hG,hGF,hGE,hnb⟩ := slab
  exact split_of_factor hc A u D S b hs hb hd P x curve free G hG hnb
    (fun Q hQ => hGF.trans (eqs Q hQ)) (fun h => hGE (h.trans openMatch))

end EAC.ResultI.Count.HP.Path.Relative
end
