import IUBernoulli1075

/-! Three disjoint sets of reduced words. A conjugate of any nontrivial
kernel letter sends the complement of its own set into that set. -/
namespace IU1075.Source
open Monoid Monoid.CoprodI Monoid.CoprodI.Word InvariantsUniversality.JPCube
open scoped Classical
noncomputable section
variable {M : Bool → Type} [∀ i, Group (M i)]

def leading (w : Word M) : M true := (equivPair true w).head

theorem left_mul (v : M true) (w : Word M) :
    leading (of v • w) = v * leading w := by
  unfold leading
  rw [equivPair_smul_same]

theorem alternate {a : M false} (ha : a ≠ 1) (w : Word M) (h : leading w ≠ 1) :
    leading (of a • w) = 1 := by
  have start : w.fstIdx = some true := by
    by_contra hn
    apply h
    unfold leading
    rw [equivPair_eq_of_fstIdx_ne hn]
  have n : w.fstIdx ≠ some false := by simp [start]
  have e : (of a • w : Word M) = cons a w n ha := (cons_eq_smul (h1 := n) (h2 := ha)).symm
  have hn : (of a • w : Word M).fstIdx ≠ some true := by rw [e,fstIdx_cons]; decide
  unfold leading
  rw [equivPair_eq_of_fstIdx_ne hn]

theorem sends {a : M false} (ha : a ≠ 1) (v : M true) (w : Word M)
    (h : leading w ≠ v) :
    leading ((of v * of a * (of v)⁻¹) • w) = v := by
  rw [← map_inv,mul_smul,mul_smul,left_mul,alternate ha,mul_one]
  rw [left_mul]
  exact fun he => h ((inv_mul_eq_one.mp he).symm)

theorem three_sets (r : Cantor) {K : Type} [Group K] (ρ : Λ r →* K)
    (ne : ¬∃ φ : (Bank.F₂ ⧸ Bank.bank r) →* K, Function.Injective φ) :
    ∃ (g : Fin 3 → Λ r) (A : Fin 3 → Set (Λ r)),
      (∀ i, ρ (g i) = 1) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i x, x ∉ A i → g i * x ∈ A i := by
  let ι := MonoidHom.inr SL (CoprodI (factor r))
  let φ : factor r false →* K := (ρ.comp ι).comp of
  have ex : ∃ a : factor r false, a ≠ 1 ∧ φ a = 1 := by
    by_contra! h
    apply ne
    refine ⟨φ,(MonoidHom.ker_eq_bot_iff φ).mp (eq_bot_iff.mpr ?_)⟩
    intro a ha
    exact show a = 1 from by_contra (fun hn => h a hn (MonoidHom.mem_ker.mp ha))
  obtain ⟨a,ha,hφ⟩ := ex
  let v : Fin 3 → factor r true := fun i => Multiplicative.ofAdd (i.val : ℤ)
  have hv : Function.Injective v := by
    intro i j e
    have eq : (i.val : ℤ) = j.val := Multiplicative.ofAdd.injective e
    omega
  let g (i : Fin 3) := ι (of (v i) * of a * (of (v i))⁻¹)
  let A (i : Fin 3) : Set (Λ r) := {x | leading (Word.equiv x.2) = v i}
  refine ⟨g,A,?_,?_,?_⟩
  · intro i
    have e : ρ (ι (of a)) = 1 := hφ
    simp only [g,map_mul,map_inv,e,mul_one,mul_inv_cancel]
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij (hv ((show leading (Word.equiv x.2) = v i from hi).symm.trans hj))
  intro i x hx
  change leading ((of (v i) * of a * (of (v i))⁻¹ * x.2) • (empty : Word (factor r))) = v i
  rw [mul_smul]
  exact sends ha _ _ hx

end
end IU1075.Source
