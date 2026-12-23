module
public import JointGroupsNaturalGroupTailExact
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
open scoped Cardinal
open Nat
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.OneCut
noncomputable section

theorem primary_pow_smul_surj {p : ℕ} (hp : p.Prime) (t : ℕ) :
    Function.Surjective (fun x : Pp p => (p^t : ℕ) • x) := by
  intro x
  obtain ⟨a,rfl⟩ := localizedResidue_surjective p hp.ne_zero x
  refine ⟨localizedResidue p (rootAt p hp.ne_zero t * a),?_⟩
  change (p^t : ℕ) • localizedResidue p (rootAt p hp.ne_zero t * a) = localizedResidue p a
  rw [← map_nsmul]
  apply congrArg (localizedResidue p)
  calc
    _ = ((p^t : ℕ) • rootAt p hp.ne_zero t) * a := by simp only [nsmul_eq_mul,mul_assoc]
    _ = a := by rw [rootAt_eq_one,one_mul]

theorem primary_smul_coprime_surj {p n : ℕ} (h : p.Coprime n) :
    Function.Surjective (fun x : Pp p => n • x) := by
  intro x
  obtain ⟨t,ht⟩ := primaryCircle_primary p x
  have hnt : n.Coprime (p ^ t) := h.symm.pow_right t
  let a := Int.gcdA (n : ℤ) ((p^t : ℕ) : ℤ)
  let b := Int.gcdB (n : ℤ) ((p^t : ℕ) : ℤ)
  have hb : (n : ℤ) * a + ((p^t : ℕ) : ℤ) * b = 1 := by
    simpa only [a,b,Int.gcd_natCast_natCast,hnt.gcd_eq_one,Nat.cast_one] using
      (Int.gcd_eq_gcd_ab (n : ℤ) ((p^t : ℕ) : ℤ)).symm
  refine ⟨a • x,?_⟩
  have hkill : (((p^t : ℕ) : ℤ) * b) • x = 0 := by
    rw [mul_comm,← smul_smul,natCast_zsmul,ht,smul_zero]
  have hmain := congrArg (fun z : ℤ => z • x) hb
  rw [add_zsmul,hkill,add_zero,one_zsmul,← smul_smul,natCast_zsmul] at hmain
  exact hmain

@[instance_reducible] def primaryDivByNat {p : ℕ} (hp : p.Prime) : DivisibleBy (Pp p) ℕ :=
  divisibleByOfSMulRightSurj _ _ (fun {n} hn x => by
    let a := ordCompl[p] n
    have hnap : (p ^ n.factorization p) * a = n := Nat.ordProj_mul_ordCompl_eq_self n p
    obtain ⟨y,hy⟩ := primary_pow_smul_surj hp (n.factorization p) x
    obtain ⟨z,hz⟩ := primary_smul_coprime_surj (Nat.coprime_ordCompl hp hn) y
    refine ⟨z,?_⟩
    change n • z = x
    change a • z = y at hz
    change (p ^ n.factorization p : ℕ) • y = x at hy
    rw [← hnap,mul_smul,hz,hy])

@[instance_reducible] def primaryDivByInt {p : ℕ} (hp : p.Prime) : DivisibleBy (Pp p) ℤ := by
  let : DivisibleBy (Pp p) ℕ := primaryDivByNat hp
  exact AddGroup.divisibleByIntOfDivisibleByNat _

theorem joint_valency_single_Pruefer {p : ℕ} (hp : p.Prime) :
    sInf {q | AllInternalCover Komega.{u} q} =
      ⨅ m : ℕ, Order.cof (GroupTail (Multiplicative (ULift.{u} (Pp p))) m) := by
  let f : Pp p ≃+ ULift.{u} (Pp p) := AddEquiv.ulift.symm
  let : DivisibleBy (Pp p) ℤ := primaryDivByInt hp
  let : DivisibleBy (ULift.{u} (Pp p)) ℤ :=
    f.surjective.divisibleBy f (fun a n => map_zsmul f n a)
  have hd : Cardinal.mk (ULift.{u} (Pp p)) ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
    have h : Cardinal.lift.{u} (Cardinal.mk (Pp p)) ≤ Cardinal.lift.{u} (ℵ₀ : Cardinal.{0}) :=
      Cardinal.lift_le.mpr (mk_primary_le p hp.ne_zero)
    rw [Cardinal.lift_aleph0] at h
    rw [Cardinal.mk_uLift]
    exact h.trans (Cardinal.cantor _).le
  let g : Multiplicative (Pp p) ≃* Multiplicative (ULift.{u} (Pp p)) := f.toMultiplicative
  exact joint_valency_group_number hd hp g.toMonoidHom g.injective

#print axioms joint_valency_single_Pruefer
end
end IU.Root.Ch17.JointGroups
