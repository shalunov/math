import LocalArrows1639

/-! On a fresh coordinate of the small divisible group take a tag of
exact order d, including infinite order when d = 0. Take a d-th root on
the old coordinates without introducing any new support there. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Abelian
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K : Fiber κ B} {p q r : B} {i : Slot κ}

theorem root (i : Slot κ) (d : ℕ) (c : SmallDivisible κ) (hc : c i = 0)
    (hz : d = 0 → c = 0) :
    ∃ a : SmallDivisible κ, (d : ℤ) • a = c ∧ addOrderOf (a i) = d ∧
      ∀ j, a j ≠ 0 → j = i ∨ c j ≠ 0 := by
  classical
  let U := ULift.{u} RationalDivisibleAtom
  let up : RationalDivisibleAtom →+ U := ⟨⟨ULift.up,rfl⟩,fun _ _ => rfl⟩
  let tag := up (rationalOrderTag d)
  have ho : addOrderOf tag = d :=
    (addOrderOf_injective up (fun _ _ h => congrArg ULift.down h) _).trans
      (rationalOrderTag_order _)
  let f (x : U) := if x = 0 then 0 else DivisibleBy.div x (d : ℤ)
  have hf : f 0 = 0 := ite_eq_left rfl
  let a := Finsupp.single i tag + Finsupp.mapRange f hf c
  have at_i : a i = tag := by
    unfold a
    rw [Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.mapRange_apply,hc,hf,add_zero]
  have away (j : Slot κ) (h : j ≠ i) : a j = f (c j) := by
    simp only [a,Finsupp.add_apply,Finsupp.single_eq_of_ne h,Finsupp.mapRange_apply,zero_add]
  refine ⟨a,?_,by rw [at_i,ho],fun j h => or_iff_not_imp_left.mpr fun h' e =>
    h ((away j h').trans ((congrArg f e).trans hf))⟩
  apply Finsupp.ext
  intro j
  rw [Finsupp.smul_apply]
  by_cases he : j = i
  · subst j
    rw [at_i,hc,← ho]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl
  rw [away j he]
  by_cases h : c j = 0
  · rw [h,hf,smul_zero]
  have hn : d ≠ 0 := fun e => h (by rw [hz e,Finsupp.zero_apply])
  unfold f
  rw [ite_eq_right h]
  exact DivisibleBy.div_cancel _ (Int.natCast_ne_zero.mpr hn)

abbrev Links (K : Fiber κ B) := Set (B × K.Point × SmallDivisible κ)
variable {R S : Links K} {x y : K.Point} {a b : SmallDivisible κ}

def Used (R : Links K) (q : B) (i : Slot κ) : Prop :=
  ∀ r : B, ⊥ < r → r ≤ q → ∃ s : B, ⊥ < s ∧ s ≤ r ∧
    ∃ x : K.Point, s ≤ x.val i ∧ ∃ a : SmallDivisible κ, (s,x,a) ∈ R

theorem Used.mono (h : Used R p i) (hR : R ⊆ S) (hq : q ≤ p) : Used S q i := by
  intro r hr hrq
  obtain ⟨s,hs,hsr,x,hx,a,ha⟩ := h r hr (hrq.trans hq)
  exact ⟨s,hs,hsr,x,hx,a,hR ha⟩

structure Good (R : Links K) : Prop where
  unit : ∀ q, (q,1,0) ∈ R
  restrict : ∀ {p q x a}, q ≤ p → (p,x,a) ∈ R → (q,x,a) ∈ R
  change : ∀ {q x y a}, q ≤ K.equal x y → (q,x,a) ∈ R → (q,y,a) ∈ R
  mul : ∀ {q x y a b}, (q,x,a) ∈ R → (q,y,b) ∈ R → (q,x*y,a+b) ∈ R
  inv : ∀ {q x a}, (q,x,a) ∈ R → (q,x⁻¹,-a) ∈ R
  detect : ∀ {q x a}, ⊥ < q → (q,x,a) ∈ R → (q ≤ K.equal x 1 ↔ a = 0)
  support : ∀ {q x a}, (q,x,a) ∈ R → ∀ i, a i ≠ 0 → Used R q i

theorem Good.pow (h : Good R) (hx : (q,x,a) ∈ R) (n : ℕ) : (q,x^n,n • a) ∈ R := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact h.unit _
  | succ n ih => rw [pow_succ,succ_nsmul]; exact h.mul ih hx

theorem Good.zpow (h : Good R) (hx : (q,x,a) ∈ R) (n : ℤ) : (q,x^n,n • a) ∈ R := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast,natCast_zsmul] using h.pow hx n
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,neg_smul,← Nat.cast_succ,zpow_natCast,natCast_zsmul]
    exact h.inv (h.pow hx _)

theorem shift {x y : K.Point} : q ≤ K.equal (x*y⁻¹) 1 ↔ q ≤ K.equal x y := by
  constructor
  · intro h
    simpa only [inv_mul_cancel_right,one_mul] using K.mult h (K.identical y)
  · intro h
    simpa only [mul_inv_cancel] using K.mult h (K.identical y⁻¹)

theorem Good.same (h : Good R) (hp : ⊥ < q) (hx : (q,x,a) ∈ R) (hy : (q,y,b) ∈ R) :
    q ≤ K.equal x y ↔ a = b := by
  rw [← shift,h.detect hp (h.mul hx (h.inv hy)),← sub_eq_add_neg,sub_eq_zero]

end IU1639.NamedGroup.Abelian
