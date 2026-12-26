import LocalCoordinates1639

/-! The least positive exponent entering the old relation can be
decided after shrinking the piece. Order zero means no such exponent
on any nonzero refinement. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Abelian
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K : Fiber κ B} {p q r : B} {i : Slot κ}
variable {R S : Links K} {x y : K.Point} {a b : SmallDivisible κ}

def Hits (R : Links K) (p : B) (x : K.Point) (d : ℕ) : Prop :=
  0 < d ∧ ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ c, (q,x^(d : ℤ),c) ∈ R

theorem local_order (h : Good R) (x : K.Point) (hp : ⊥ < p) :
    ∃ (q : B) (d : ℕ) (c : SmallDivisible κ), ⊥ < q ∧ q ≤ p ∧
      (q,x^(d : ℤ),c) ∈ R ∧ (d = 0 → c = 0) ∧
      ∀ r : B, ⊥ < r → r ≤ q → ∀ (n : ℤ) (b : SmallDivisible κ),
        (r,x^n,b) ∈ R → (d : ℤ) ∣ n := by
  classical
  by_cases hh : ∃ d, Hits R p x d
  · let d := Nat.find hh
    obtain ⟨hd,q,hq,hqp,c,hc⟩ := show Hits R p x d from Nat.find_spec hh
    refine ⟨q,d,c,hq,hqp,hc,fun e => (hd.ne' e).elim,fun r hr hrq n b hb => ?_⟩
    apply Int.dvd_iff_emod_eq_zero.mpr
    by_contra hn
    have hd' : (0 : ℤ) < d := Int.natCast_pos.mpr hd
    have h₀ := Int.emod_nonneg n hd'.ne'
    have h₁ := Int.emod_lt_of_pos n hd'
    have h₂ := h.mul hb (h.inv (h.zpow (h.restrict hrq hc) (n / d)))
    rw [← zpow_mul,← zpow_sub,show n - d*(n/(d : ℤ)) = n % d from
      sub_eq_of_eq_add (Int.emod_add_mul_ediv n d).symm] at h₂
    have ht : Hits R p x (n % d).toNat := by
      refine ⟨by omega,r,hr,hrq.trans hqp,b + -((n / (d : ℤ)) • c),?_⟩
      rw [Int.toNat_of_nonneg h₀]
      exact h₂
    have he : d ≤ (n % d).toNat := Nat.find_min' hh ht
    omega
  · refine ⟨p,0,0,hp,le_rfl,by rw [Nat.cast_zero,zpow_zero]; exact h.unit _,fun _ => rfl,
      fun r hr hrp n b hb => ?_⟩
    by_cases hn : n = 0
    · rw [hn]; exact dvd_zero _
    exfalso
    apply hh
    refine ⟨n.natAbs,Int.natAbs_pos.mpr hn,r,hr,hrp,?_⟩
    rw [Int.natCast_natAbs]
    rcases le_total 0 n with he|he
    · rw [abs_of_nonneg he]
      exact ⟨_,hb⟩
    · rw [abs_of_nonpos he,zpow_neg]
      exact ⟨_,h.inv hb⟩

def Fresh (R : Links K) (p : B) (i : Slot κ) : Prop :=
  ∀ q, ⊥ < q → q ≤ p → ∀ x a, (q,x,a) ∈ R → a i = 0

theorem choose_image (h : Good R) (x : K.Point) (hp : ⊥ < p) (hi : Fresh R p i) :
    ∃ (q : B) (a : SmallDivisible κ), ⊥ < q ∧ q ≤ p ∧
      (∀ j, a j ≠ 0 → j = i ∨ Used R q j) ∧
      ∀ r : B, ⊥ < r → r ≤ q → ∀ (n : ℤ) (y : K.Point) (b : SmallDivisible κ),
        (r,y*x^n,b+n • a) ∈ R → (r ≤ K.equal y 1 ↔ b = 0) := by
  obtain ⟨q,d,c,hq,hqp,hc,hz,ho⟩ := local_order h x hp
  obtain ⟨a,ha,ht,hs⟩ := root i d c (hi q hq hqp _ _ hc) hz
  refine ⟨q,a,hq,hqp,fun j hj => (hs j hj).imp_right (h.support hc j),
    fun r hr hrq n y b hb => ?_⟩
  have hit (hd : (d : ℤ) ∣ n) : (r,x^n,n • a) ∈ R := by
    obtain ⟨k,rfl⟩ := hd
    rw [zpow_mul,mul_comm (d : ℤ),mul_smul,ha]
    exact h.zpow (h.restrict hrq hc) k
  constructor
  · intro he
    have hh := K.mult he (K.identical (q := r) (x^n))
    rw [one_mul] at hh
    have hb' := h.change hh hb
    have eq := (h.same hr hb' (hit (ho r hr hrq _ _ hb'))).mp (K.identical _)
    exact add_right_cancel (eq.trans (zero_add _).symm)
  · intro he
    subst b
    rw [zero_add] at hb
    have hv := hi r hr (hrq.trans hqp) _ _ hb
    rw [Finsupp.smul_apply] at hv
    have hd : (d : ℤ) ∣ n := ht ▸ (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hv)
    have hh := (h.same hr hb (hit hd)).mpr rfl
    simpa only [mul_inv_cancel_right,mul_inv_cancel] using
      K.mult hh (K.identical (q := r) (x^n)⁻¹)

end IU1639.NamedGroup.Abelian
