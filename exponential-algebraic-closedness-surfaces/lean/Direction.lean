module
public import DisplayEq
public import Partition
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count
variable {n : ℕ} {L : Type} [Field L]

def pair (P : Pattern (ExpIndex n)) (i j : ExpIndex n) :=
  ∃ u ∈ P, i ∈ u ∧ j ∈ u

def row (i j : ExpIndex n) := asRow i - asRow j

def ruling (a : Row n) (l : Fin n) (z : Fin n → L) (i : Fin n) : L :=
  z i ^ a l / (if l = i then ∏ j, z j ^ a j else 1)

def mon (z : Fin n → L) (i : ExpIndex n) : L :=
  ∏ j, z j ^ i j

theorem mon_eq (z : Fin n → L) (i : ExpIndex n) :
    mon z i = ∏ j ∈ i.support, z j ^ i j :=
  (Finsupp.prod_fintype i (fun k m => z k ^ m) (by simp)).symm

theorem ruling_eq {a : Row n} {l : Fin n} {i j : ExpIndex n}
    (h : ∀ k, a l * row i j k = a k * row i j l)
    (z : Fin n → L) (hz : ∀ k, z k ≠ 0) :
    mon (ruling a l z) i = mon (ruling a l z) j := by
  have hn (k) : ruling a l z k ≠ 0 := by
    unfold ruling
    apply div_ne_zero (zpow_ne_zero _ (hz k))
    split_ifs
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hz j)
    · exact one_ne_zero
  have e : ∏ k, ruling a l z k ^ row i j k = 1 := by
    let Z := ∏ k, z k ^ a k
    have den : ∏ k, (if l = k then Z else 1) ^ row i j k = Z ^ row i j l := by
      rw [Finset.prod_eq_single l]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hu : (∏ k, (z k ^ a l) ^ row i j k) = Z ^ row i j l := by
      unfold Z
      rw [← Finset.prod_zpow]
      apply Finset.prod_congr rfl
      intro k _
      rw [← zpow_mul,h,zpow_mul]
    simp only [ruling,div_zpow,Finset.prod_div_distrib]
    rw [den,hu,div_self]
    exact zpow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz k))
  simp only [row,asRow,Pi.sub_apply,zpow_sub₀ (hn _),zpow_natCast,Finset.prod_div_distrib] at e
  exact (div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hn k))).mp e

theorem mon_mul (z w : Fin n → L) (i : ExpIndex n) :
    mon (fun j => z j * w j) i = mon z i * mon w i := by
  simp [mon,mul_pow,Finset.prod_mul_distrib]

theorem mon_exp (x : Vec n) (i : ExpIndex n) : mon (expo x) i = Complex.exp (lin (asRow i) x) := by
  rw [← chi_expo]
  simp [mon,chi,asRow]

theorem generic_field (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (_ : IsAlgClosed E)
      (j : S →ₐ[ℂ] E), Function.Injective j := by
  let B := FractionRing S
  let E := AlgebraicClosure B
  let u : S →+* E := (algebraMap B E).comp (algebraMap S B)
  let : Algebra ℂ E := (u.comp (algebraMap ℂ S)).toAlgebra
  exact ⟨E,inferInstance,inferInstance,inferInstance,⟨u,fun _ => rfl⟩,
    (algebraMap B E).injective.comp (IsFractionRing.injective S B)⟩

theorem ruled_variables [IsAlgClosed L] (x : Vec n) (v : Fin n → L) (hv : ∀ j, v j ≠ 0)
    (c : ℂ →+* L) (a : Row n) (l : Fin n) (hl : a l ≠ 0) :
    ∃ z : Fin n → L, (∀ j, z j ≠ 0) ∧ ∀ j, j ≠ l →
      c (expo x j) * ruling a l z j = v j := by
  have hc (j) : c (expo x j) ≠ 0 := fun e => expo_torus x j (c.injective (e.trans (map_zero c).symm))
  have h (j) : ∃ b : L, b ≠ 0 ∧ b ^ a l = v j / c (expo x j) := by
    let y := v j / c (expo x j)
    have hy : y ≠ 0 := div_ne_zero (hv j) (hc j)
    have hp := Int.natAbs_pos.mpr hl
    rcases lt_or_gt_of_ne hl with hn|hn
    · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq y⁻¹ hp
      refine ⟨b,fun e => inv_ne_zero hy (hb.symm.trans (by rw [e,zero_pow hp.ne'])),?_⟩
      rw [← neg_neg (a l),zpow_neg,← show ((a l).natAbs : ℤ) = -a l from by omega,zpow_natCast,hb,inv_inv]
    · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq y hp
      exact ⟨b,fun e => hy (hb.symm.trans (by rw [e,zero_pow hp.ne'])),by
        rw [← show ((a l).natAbs : ℤ) = a l from by omega,zpow_natCast]; exact hb⟩
  choose z hz he using h
  refine ⟨z,hz,fun j hj => ?_⟩
  rw [ruling,ite_eq_right (Ne.symm hj),div_one,he,mul_div_cancel₀ _ (hc j)]
end EAC.ResultI.Count
end
