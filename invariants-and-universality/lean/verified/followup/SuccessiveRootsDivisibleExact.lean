module
public import SuccessiveRootsBorelGroupExact
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.LevelDivision InvariantsUniversality.Coordinates IU.Root.Ch17.JointGroups
noncomputable section

def DivisibleAbelian (D : Type u) [AddCommGroup D] : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x : D, ∃ y, m • y = x

theorem divisible_int {D : Type u} [AddCommGroup D] (hD : DivisibleAbelian D)
    (a : ℤ) (ha : a ≠ 0) (x : D) : ∃ y, a • y = x := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := by
      apply Nat.pos_of_ne_zero
      intro h; subst n; exact ha rfl
    obtain ⟨y,hy⟩ := hD n hn x
    exact ⟨y,by rw [Int.ofNat_eq_natCast,natCast_zsmul,hy]⟩
  | negSucc n =>
    obtain ⟨y,hy⟩ := hD (n+1) (by omega) (-x)
    exact ⟨y,by change (-((n+1 : ℕ):ℤ)) • y = x; rw [neg_zsmul,natCast_zsmul,hy,neg_neg]⟩

theorem divisible_injective {D : Type u} [AddCommGroup D] (hD : DivisibleAbelian D) :
    Module.Injective ℤ D := by
  apply Module.Baer.injective
  intro I g
  let a := Submodule.IsPrincipal.generator I
  have ha : a ∈ I := Submodule.IsPrincipal.generator_mem I
  by_cases e : a=0
  · refine ⟨0,?_⟩
    intro x hx
    have h : a ∣ x := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_generator I).symm ▸ hx)
    have hx0 : x = 0 := zero_dvd_iff.mp (e ▸ h)
    subst x
    exact (map_zero g).symm
  · obtain ⟨y,hy⟩ := divisible_int hD a e (g ⟨a,ha⟩)
    refine ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight y,fun x hx => ?_⟩
    have hx' : a ∣ x := Ideal.mem_span_singleton.mp (Ideal.span_singleton_generator I ▸ hx)
    obtain ⟨k,hk⟩ := hx'
    have eq : (⟨x,hx⟩ : I) = k • (⟨a,ha⟩ : I) :=
      Subtype.ext (by change x=k*a; rw [hk,mul_comm])
    change x • y = _
    rw [eq,map_smul,hk,mul_comm a, mul_smul,hy]

theorem divisible_extend {A B D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (hD : DivisibleAbelian D) (i : A →+ B) (hi : Function.Injective i) (f : A →+ D) :
    ∃ F : B →+ D, ∀ a, F (i a) = f a := by
  obtain ⟨g,hg⟩ := (divisible_injective hD).out i.toIntLinearMap hi f.toIntLinearMap
  exact ⟨g.toAddMonoidHom,hg⟩

theorem circle_divisible : DivisibleAbelian RationalCircle :=
  fun _ hm x => ⟨circleRoot _ x,circleRoot_spec hm x⟩

theorem liftCircle_divisible : DivisibleAbelian (ULift.{u} RationalCircle) := by
  intro n hn x
  obtain ⟨y,hy⟩ := circle_divisible n hn x.down
  exact ⟨⟨y⟩,ULift.ext hy⟩

theorem product_divisible {J : Type u} {D : Type u} [AddCommGroup D]
    (hD : DivisibleAbelian D) : DivisibleAbelian (J → D) := by
  intro m hm x
  choose f hf using fun i => hD m hm (x i)
  exact ⟨f,funext hf⟩

theorem quotient_divisible {D : Type u} [AddCommGroup D] (P : AddSubgroup D)
    (hD : DivisibleAbelian D) : DivisibleAbelian (D ⧸ P) := by
  intro m hm x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective P x
  obtain ⟨b,hb⟩ := hD m hm a
  exact ⟨QuotientAddGroup.mk' P b, by rw [← map_nsmul,hb]⟩

def torsionPart (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ m : ℕ, 0 < m ∧ m • x = 0}
  zero_mem' := ⟨1,Nat.one_pos,nsmul_zero _⟩
  add_mem' := by
    rintro a b ⟨m,hm,ha⟩ ⟨n,hn,hb⟩
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    rw [nsmul_add,mul_comm m n,mul_smul,ha,nsmul_zero,mul_comm n m,mul_smul,hb,nsmul_zero,zero_add]
  neg_mem' := by
    rintro a ⟨m,hm,ha⟩
    exact ⟨m,hm,by rw [smul_neg,ha,neg_zero]⟩

def inclTorsion (A : Type u) [AddCommGroup A] := (torsionPart A).subtype

theorem quotient_torsionfree {A : Type u} [AddCommGroup A]
    (m : ℕ) (hm : 0 < m) (q : A ⧸ torsionPart A) (h : m • q = 0) : q = 0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (torsionPart A) q
  rw [← map_nsmul] at h
  obtain ⟨n,hn,hx⟩ := (QuotientAddGroup.eq_zero_iff (N:=torsionPart A) _).mp h
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨n*m,Nat.mul_pos hn hm,(mul_smul n m a).trans hx⟩

abbrev QEnvelope (A : Type u) [AddCommGroup A] :=
  LocalizedModule (Submonoid.pos ℤ) (A ⧸ torsionPart A)
noncomputable instance (A : Type u) [AddCommGroup A] : Module ℚ (QEnvelope A) :=
  LocalizedModule.moduleOfIsLocalization ..

def rationalInclude (A : Type u) [AddCommGroup A] : (A ⧸ torsionPart A) →+ QEnvelope A :=
  (LocalizedModule.mkLinearMap (Submonoid.pos ℤ) _).toAddMonoidHom

theorem rationalInclude_injective (A : Type u) [AddCommGroup A] : Function.Injective (rationalInclude A) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro q hq
  have e := LocalizedModule.mk_eq.mp (show LocalizedModule.mk q (1 : Submonoid.pos ℤ) =
      LocalizedModule.mk 0 (1 : Submonoid.pos ℤ) by
    change rationalInclude A q = rationalInclude A 0
    rw [map_zero]; exact hq)
  obtain ⟨n,hn⟩ := e
  have hf : (n.val.natAbs) • q = 0 := by
    have eq : n.val • q = 0 := by
      change n.val • (1:ℤ) • q = n.val • (1:ℤ) • (0 : A ⧸ torsionPart A) at hn
      simpa using hn
    have hp : (0:ℤ) < n.val := n.property
    rw [← natCast_zsmul,Int.natAbs_of_nonneg (le_of_lt hp)]
    exact eq
  exact quotient_torsionfree _ (Int.natAbs_pos.mpr (ne_of_gt n.property)) q hf

theorem rationalEnvelope_size (A : Type) [AddCommGroup A] :
    Cardinal.mk (QEnvelope A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  apply le_trans (Cardinal.mk_le_of_surjective (f:=fun p : A × Submonoid.pos ℤ =>
    LocalizedModule.mk (QuotientAddGroup.mk' (torsionPart A) p.1) p.2) ?_)
  · rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact le_trans (mul_le_mul' (le_max_left _ _) (le_trans (Cardinal.mk_le_aleph0) (le_max_right _ _)))
      (le_of_eq (Cardinal.mul_eq_self (le_max_right _ _)))
  · intro q
    induction q using LocalizedModule.induction_on with
    | _ a z =>
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (torsionPart A) a
      exact ⟨(x,z),rfl⟩

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.divisible_extend
#print axioms InvariantsUniversality.SuccessiveRoots.rationalInclude_injective
#print axioms InvariantsUniversality.SuccessiveRoots.rationalEnvelope_size
