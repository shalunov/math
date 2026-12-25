import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Order.Zorn
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem sSupIndep_insert_of_disjoint {L : Type u} [CompleteLattice L] [IsModularLattice L]
    {S : Set L} {C : L} (hS : sSupIndep S) (hC : Disjoint C (sSup S)) (hne : C ∉ S) :
    sSupIndep (insert C S) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · apply hC.mono_right (sSup_le_sSup ?_)
    intro y hy
    exact (Set.mem_insert_iff.mp hy.1).resolve_left (fun h => hy.2 (Set.mem_singleton_iff.mpr h))
  · have hxc : x ≠ C := fun h => hne (h ▸ hx)
    have hcut : (insert C S) \ {x} = insert C (S \ {x}) := by
      rw [Set.insert_sdiff_of_notMem]
      exact fun h => hxc (Set.mem_singleton_iff.mp h).symm
    rw [hcut,sSup_insert,sup_comm]
    apply (hS hx).disjoint_sup_right_of_disjoint_sup_left
    exact hC.symm.mono_left (sup_le (le_sSup hx) (sSup_le_sSup Set.sdiff_subset))

/-- Essential independent cyclic sum; no structure theorem for arbitrary abelian groups. -/
theorem exists_essential_cyclic_sum (A : Type u) [AddCommGroup A] :
    ∃ S : Set (Submodule ℤ A), sSupIndep S ∧
      (∀ K ∈ S, ∃ x : A, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x) = K) ∧
      ∀ L : Submodule ℤ A, Disjoint L (sSup S) → L = ⊥ := by
  classical
  let T : Set (Set (Submodule ℤ A)) :=
    {S | sSupIndep S ∧ ∀ K ∈ S, K ≠ ⊥ ∧
      ∃ x : A, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x) = K}
  obtain ⟨S,hS⟩ := zorn_subset T (by
    intro c hc hcd
    refine ⟨⋃₀ c,⟨iSupIndep_sUnion_of_directed hcd.directedOn (fun U hU => (hc hU).1),?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    intro K hK
    obtain ⟨U,hU,hKU⟩ := Set.mem_sUnion.mp hK
    exact (hc hU).2 K hKU)
  refine ⟨S,hS.prop.1,fun K hK => (hS.prop.2 K hK).2,?_⟩
  intro L hL
  by_contra hn
  have hns : ¬ L ≤ ⊥ := fun h => hn (le_bot_iff.mp h)
  obtain ⟨x,hx,hx₀⟩ := Set.not_subset.mp hns
  have hxne : x ≠ 0 := fun h => hx₀ (by simp [h])
  let C := AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)
  have hxC : x ∈ C := AddSubgroup.mem_zmultiples x
  have hCL : C ≤ L := by
    intro y hy
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (show y ∈ AddSubgroup.zmultiples x from hy)
    exact L.smul_mem n hx
  have hCne : C ≠ ⊥ := fun h => hxne (by simpa only [Submodule.mem_bot] using (show x ∈ (⊥ : Submodule ℤ A) from h ▸ hxC))
  have hCdis := hL.mono_left hCL
  have hno : C ∉ S := fun h => hCne (disjoint_self.mp (hCdis.mono_right (le_sSup h)))
  have hnew : insert C S ∈ T := ⟨sSupIndep_insert_of_disjoint hS.prop.1 hCdis hno,by
    intro K hK
    rcases Set.mem_insert_iff.mp hK with rfl | hK
    · exact ⟨hCne,x,rfl⟩
    · exact hS.prop.2 K hK⟩
  exact hno (hS.le_of_ge hnew (Set.subset_insert _ _) (Set.mem_insert _ _))

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem prime_power_socle {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {x y : A} (h : addOrderOf x = p^(n+1))
    (hy : y ∈ AddSubgroup.zmultiples x) (hy0 : y ≠ 0) :
    (p^n : ℕ) • x ∈ AddSubgroup.zmultiples y := by
  obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  let d := j.gcd (↑(p^(n+1)) : ℤ)
  have hdiv : d ∣ p^(n+1) := by
    change j.gcd (↑(p^(n+1)) : ℤ) ∣ _
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨m,hm,hd⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hmlt : m < n+1 := by
    apply lt_of_le_of_ne hm
    intro hm'
    have hh : (↑(p^(n+1)) : ℤ) ∣ j := by
      have hh := Int.gcd_dvd_left j (↑(p^(n+1)) : ℤ)
      change (d : ℤ) ∣ j at hh
      rwa [hd,hm'] at hh
    apply hy0
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mp
    rw [h]
    exact hh
  have hle : d ∣ p^n := by
    rw [hd]
    exact pow_dvd_pow p (Nat.le_of_lt_succ hmlt)
  let N : ℤ := ((p ^ (n + 1) : ℕ) : ℤ)
  have hN : N • x = 0 := by
    change ((p ^ (n + 1) : ℕ) : ℤ) • x = 0
    rw [← h]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl
  have hbez : (d : ℤ) • x = Int.gcdA j N • (j • x) := by
    change (j.gcd N : ℤ) • x = _
    rw [Int.gcd_eq_gcd_ab j N, add_smul, mul_comm j (Int.gcdA j N), mul_smul,
      mul_comm N (Int.gcdB j N), mul_smul, hN, smul_zero, add_zero]
  obtain ⟨k,hk⟩ := hle
  have hcast : ((p ^ n : ℕ) : ℤ) = (d : ℤ) * (k : ℤ) := by
    simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : ℤ)) hk
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ) * Int.gcdA j N,?_⟩
  calc
    ((k : ℤ) * Int.gcdA j N) • (j • x) = (k : ℤ) • ((d : ℤ) • x) := by
      rw [mul_smul,hbez]
    _ = ((d : ℤ) * (k : ℤ)) • x := by rw [← mul_smul,mul_comm (k : ℤ) (d : ℤ)]
    _ = (p ^ n : ℕ) • x := by rw [← hcast,natCast_zsmul]

theorem prime_power_top_nonzero {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {x : A} (h : addOrderOf x = p^(n+1)) : (p^n : ℕ) • x ≠ 0 := by
  intro hz
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [h] at hd
  have hlt : p^n < p^(n+1) := pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev cyclicSubmodule {A : Type u} [AddCommGroup A] (x : A) : Submodule ℤ A :=
  AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)

theorem prime_bounded_high_basis {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hk : ∀ x : A, (p^(n+1) : ℕ) • x = 0) :
    ∃ S : Set (Submodule ℤ A), sSupIndep S ∧
      (∀ C ∈ S, ∃ x : A, addOrderOf x = p^(n+1) ∧ cyclicSubmodule x = C) ∧
      (∀ x : A, (p^n : ℕ) • x ∈ sSup S) := by
  classical
  let Cand : Set (Set (Submodule ℤ A)) :=
    {S | sSupIndep S ∧ ∀ C ∈ S, ∃ x : A, addOrderOf x = p^(n+1) ∧ cyclicSubmodule x = C}
  obtain ⟨S,hS⟩ := zorn_subset Cand (by
    intro chain hC hchain
    refine ⟨⋃₀ chain,⟨iSupIndep_sUnion_of_directed hchain.directedOn (fun s hs => (hC hs).1),?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    intro X hX
    obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hX
    exact (hC hs).2 X hx)
  refine ⟨S,hS.prop.1,hS.prop.2,?_⟩
  intro x
  by_cases hx : (p^n : ℕ) • x = 0
  · rw [hx]; exact (sSup S).zero_mem
  have horder : addOrderOf x = p^(n+1) := by
    obtain ⟨k,hk',h⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x))
    have he : k = n+1 := by
      by_contra hne
      have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne hk' hne)
      exact hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp (h ▸ pow_dvd_pow p hlt))
    rwa [he] at h
  let C := cyclicSubmodule x
  have htop : (p^n : ℕ) • x ∈ C :=
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) _
  by_cases hin : C ∈ S
  · exact (le_sSup hin) htop
  have hnd : ¬Disjoint C (sSup S) := fun hd => hin (hS.le_of_ge
    (show insert C S ∈ Cand from ⟨sSupIndep_insert_of_disjoint hS.prop.1 hd hin,fun K hK =>
      (Set.mem_insert_iff.mp hK).elim (fun h => ⟨x,horder,h.symm⟩) (hS.prop.2 K)⟩)
    (Set.subset_insert _ _) (Set.mem_insert _ _))
  obtain ⟨y,hy,hy₀⟩ := Set.not_subset.mp
    (show ¬ (C ⊓ sSup S : Submodule ℤ A) ≤ ⊥ from fun h => hnd (disjoint_iff_inf_le.mpr h))
  have hne : y ≠ 0 := fun h => hy₀ (by simp [h])
  have hyC : y ∈ AddSubgroup.zmultiples x := hy.1
  have hz : (p^n : ℕ) • x ∈ AddSubgroup.zmultiples y := prime_power_socle hp n horder hyC hne
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact hj ▸ (sSup S).smul_mem j hy.2

end
end IU.Root.Ch17.JointGroups

end

section

open scoped DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev IntCyclic (n : ℕ) := ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)

def intCyclicOne (n : ℕ) : IntCyclic n := (1 : ℤ)

section Cyclic
variable {D : Type u} [AddCommGroup D]

def cyclicLinear {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) : IntCyclic n →+ D :=
  QuotientAddGroup.lift _ (zmultiplesHom D d) (fun k hk => by
    obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hk
    apply AddMonoidHom.mem_ker.mpr
    change (a * (n : ℤ)) • d = 0
    rw [← smul_smul,h,smul_zero])

theorem cyclicLinear_of {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) (k : ℤ) :
    cyclicLinear d h (k : IntCyclic n) = k • d :=
  QuotientAddGroup.lift_mk _ _ _

theorem cyclicLinear_one {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) :
    cyclicLinear d h (intCyclicOne n) = d := by
  rw [intCyclicOne,cyclicLinear_of,one_zsmul]

def clippedValue (n m : ℕ) (d : D) : D :=
  if (n : ℤ) • d = 0 ∧ (m : ℤ) • d = 0 then d else 0

theorem clippedValue_left (n m : ℕ) (d : D) : (n : ℤ) • clippedValue n m d = 0 := by
  unfold clippedValue
  split_ifs with h
  · exact h.1
  · exact smul_zero _

theorem clippedValue_right (n m : ℕ) (d : D) : (m : ℤ) • clippedValue n m d = 0 := by
  unfold clippedValue
  split_ifs with h
  · exact h.2
  · exact smul_zero _

def cyclicPair (n m : ℕ) (d : D) : IntCyclic n →+ IntCyclic m →+ D :=
  cyclicLinear (cyclicLinear (clippedValue n m d) (clippedValue_right n m d)) (by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (m : ℤ)) x
    change (n : ℤ) • cyclicLinear (clippedValue n m d) (clippedValue_right n m d) (k : IntCyclic m) = 0
    rw [cyclicLinear_of,smul_smul,mul_comm,← smul_smul,clippedValue_left,smul_zero])

theorem cyclicPair_one (n m : ℕ) (d : D) :
    cyclicPair n m d (intCyclicOne n) (intCyclicOne m) = clippedValue n m d := by
  rw [cyclicPair,cyclicLinear_one,cyclicLinear_one]

theorem intCyclicOne_annihilated (n : ℕ) : (n : ℤ) • intCyclicOne n = 0 := by
  change (n : ℤ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) 1) = 0
  rw [← map_zsmul,zsmul_eq_mul,mul_one]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
end Cyclic

def formsOnCyclicSums {I J : Type u} [DecidableEq I] [DecidableEq J] {D : Type u} [AddCommGroup D]
    (n : I → ℕ) (m : J → ℕ) (v : I → J → D) :
    (⨁ i, IntCyclic (n i)) →+ (⨁ j, IntCyclic (m j)) →+ D :=
  DirectSum.toAddMonoid (fun i =>
    { toFun := fun x => DirectSum.toAddMonoid (fun j => cyclicPair (n i) (m j) (v i j) x)
      map_zero' := DirectSum.addHom_ext (fun j y => by
        rw [DirectSum.toAddMonoid_of,map_zero]
        rfl)
      map_add' := fun x y => DirectSum.addHom_ext (fun j z => by
        rw [DirectSum.toAddMonoid_of,map_add]
        change (cyclicPair (n i) (m j) (v i j) x) z + (cyclicPair (n i) (m j) (v i j) y) z =
          (DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) x) (DirectSum.of _ j z)) +
          (DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) y) (DirectSum.of _ j z))
        rw [DirectSum.toAddMonoid_of,DirectSum.toAddMonoid_of]) })

theorem formsOnCyclicSums_generator {I J : Type u} [DecidableEq I] [DecidableEq J] {D : Type u} [AddCommGroup D]
    (n : I → ℕ) (m : J → ℕ) (v : I → J → D) (i : I) (j : J) :
    formsOnCyclicSums n m v (DirectSum.of _ i (intCyclicOne (n i)))
      (DirectSum.of _ j (intCyclicOne (m j))) = clippedValue (n i) (m j) (v i j) := by
  unfold formsOnCyclicSums
  rw [DirectSum.toAddMonoid_of]
  change DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) (intCyclicOne (n i)))
    (DirectSum.of _ j (intCyclicOne (m j))) = _
  rw [DirectSum.toAddMonoid_of,cyclicPair_one]

theorem intCyclicCoe_as_zsmul {n : ℕ} (k : ℤ) :
    (k : IntCyclic n) = k • intCyclicOne n := by
  change QuotientAddGroup.mk' _ k = k • QuotientAddGroup.mk' _ 1
  rw [← map_zsmul,zsmul_eq_mul,mul_one]
  rfl

theorem cyclicHom_ext {n : ℕ} {D : Type u} [AddCommGroup D]
    {f g : IntCyclic n →+ D} (h : f (intCyclicOne n) = g (intCyclicOne n)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) x
  change f (k : IntCyclic n) = g (k : IntCyclic n)
  rw [intCyclicCoe_as_zsmul,map_zsmul,map_zsmul,h]

theorem cyclicSum_hom_ext {I D : Type u} [DecidableEq I] [AddCommGroup D] (n : I → ℕ)
    {f g : (⨁ i, IntCyclic (n i)) →+ D}
    (h : ∀ i, f (DirectSum.of _ i (intCyclicOne (n i))) = g (DirectSum.of _ i (intCyclicOne (n i)))) :
    f = g := by
  apply DirectSum.addHom_ext
  intro i x
  let a := DirectSum.of (fun i : I => IntCyclic (n i)) i
  have H : f.comp a = g.comp a := cyclicHom_ext (h i)
  exact DFunLike.congr_fun H x

theorem cyclicSums_form_ext {I J D : Type u} [DecidableEq I] [DecidableEq J] [AddCommGroup D] (n : I → ℕ) (m : J → ℕ)
    {f g : (⨁ i, IntCyclic (n i)) →+ (⨁ j, IntCyclic (m j)) →+ D}
    (h : ∀ i j, f (DirectSum.of _ i (intCyclicOne (n i))) (DirectSum.of _ j (intCyclicOne (m j))) =
      g (DirectSum.of _ i (intCyclicOne (n i))) (DirectSum.of _ j (intCyclicOne (m j)))) : f = g := by
  apply cyclicSum_hom_ext n
  intro i
  exact cyclicSum_hom_ext m (h i)

end
end IU.Root.Ch17.JointGroups

end

section

namespace IU.Root.Ch17.JointGroups

/-- Stock AddCircle (1 : ℚ) is literally this additive quotient. No topology enters
the algebraic calculation. -/
abbrev RationalCircleCarrier := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

abbrev rationalCircleProject : ℚ →+ RationalCircleCarrier :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

private theorem rationalCircleProject_eq_zero (x : ℚ) :
    rationalCircleProject x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  change ((x : ℚ) : RationalCircleCarrier) = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ)
  exact QuotientAddGroup.eq_zero_iff x

def rationalCircleUnit (n : ℕ) : RationalCircleCarrier :=
  rationalCircleProject (1 / (n : ℚ))

theorem rationalCircleUnit_zsmul_zero {n : ℕ} (hn : 0 < n) (k : ℤ) :
    k • rationalCircleUnit n = 0 ↔ k ∈ AddSubgroup.zmultiples (n : ℤ) := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  change k • rationalCircleProject (1 / (n : ℚ)) = 0 ↔ _
  rw [← map_zsmul, rationalCircleProject_eq_zero]
  rw [AddSubgroup.mem_zmultiples_iff,AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨t,ht⟩
    have hdiv : (t : ℚ) = (k : ℚ) / (n : ℚ) := by
      simpa only [zsmul_eq_mul,mul_one,← mul_div_assoc] using ht
    have hmul := (eq_div_iff hnq).mp hdiv
    have htZ : t * (n : ℤ) = k := by
      apply (Int.cast_injective (α:=ℚ))
      simpa only [Int.cast_mul,Int.cast_natCast] using hmul
    exact ⟨t,(Int.zsmul_eq_mul t n).trans htZ⟩
  · rintro ⟨t,ht⟩
    have htZ : t * (n : ℤ) = k := (Int.zsmul_eq_mul t n).symm.trans ht
    have hmul : (t : ℚ) * (n : ℚ) = (k : ℚ) := by
      simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) htZ
    have hdiv := (eq_div_iff hnq).mpr hmul
    refine ⟨t,?_⟩
    simpa only [zsmul_eq_mul,mul_one,← mul_div_assoc] using hdiv

theorem rationalCircleUnit_nsmul_zero {n : ℕ} (hn : 0 < n) (k : ℕ) :
    k • rationalCircleUnit n = 0 ↔ n ∣ k := by
  rw [← natCast_zsmul, rationalCircleUnit_zsmul_zero hn, AddSubgroup.mem_zmultiples_iff,
    ← Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t, ht.symm.trans ((Int.zsmul_eq_mul t n).trans (mul_comm t n))⟩
  · rintro ⟨t,ht⟩
    exact ⟨t, (Int.zsmul_eq_mul t n).trans ((mul_comm t n).trans ht.symm)⟩

theorem rationalCircleUnit_order {n : ℕ} (hn : 0 < n) :
    addOrderOf (rationalCircleUnit n) = n := by
  apply Nat.dvd_antisymm
  · exact (addOrderOf_dvd_iff_nsmul_eq_zero).mpr ((rationalCircleUnit_nsmul_zero hn n).mpr dvd_rfl)
  · exact (rationalCircleUnit_nsmul_zero hn _).mp (addOrderOf_nsmul_eq_zero _)

theorem rationalCircle_torsion_repr {n : ℕ} (hn : 0 < n)
    {y : RationalCircleCarrier} (hy : n • y = 0) :
    ∃ k : ℤ, k • rationalCircleUnit n = y := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) y
  change n • rationalCircleProject x = 0 at hy
  rw [← map_nsmul,rationalCircleProject_eq_zero,AddSubgroup.mem_zmultiples_iff] at hy
  obtain ⟨k,hk⟩ := hy
  have hkq : (k : ℚ) = x * (n : ℚ) := by
    simpa only [zsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] using hk
  refine ⟨k,?_⟩
  change k • rationalCircleProject (1 / (n : ℚ)) = rationalCircleProject x
  rw [← map_zsmul]
  apply congrArg rationalCircleProject
  rw [zsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_eq_iff hnq).mpr hkq


end IU.Root.Ch17.JointGroups

end

section

namespace IU.Root.Ch17.JointGroups

open AddSubgroup

/-- Literal kernel proof from Mathlib GroupTheory/SpecificGroups/Cyclic,
at 56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache-2.0, Johannes Hölzl file).
It only depends on the order-of-element and generator homomorphism interfaces,
not on the full classification of cyclic automorphisms. -/
theorem additiveCyclicGenerator_kernel {G : Type*} [AddGroup G] (g : G) :
    (zmultiplesHom G g).ker = zmultiples ↑(addOrderOf g) := by
  ext
  simp_rw [AddMonoidHom.mem_ker, mem_zmultiples_iff, zmultiplesHom_apply,
    ← addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul', Int.cast_id, dvd_def, eq_comm]


end IU.Root.Ch17.JointGroups

end

section

open scoped DirectSum
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def killedBy (A : Type u) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (m • AddMonoidHom.id A).ker

theorem mem_killedBy {A : Type u} [AddCommGroup A] {m : ℕ} {a : A} :
    a ∈ killedBy A m ↔ m • a = 0 :=
  AddMonoidHom.mem_ker

abbrev RationalCircle := RationalCircleCarrier

def circleCyclicEquiv {n : ℕ} (hn : 0 < n) : IntCyclic n ≃+ killedBy RationalCircle n := by
  let c : RationalCircle := rationalCircleUnit n
  have hc : addOrderOf c = n := rationalCircleUnit_order hn
  let f := zmultiplesHom RationalCircle c
  have hker : f.ker = AddSubgroup.zmultiples (n : ℤ) := by rw [show f.ker = _ from additiveCyclicGenerator_kernel c,hc]
  let F := QuotientAddGroup.lift (AddSubgroup.zmultiples (n : ℤ)) f hker.symm.le
  have hF (k : ℤ) : F (k : IntCyclic n) = k • c := QuotientAddGroup.lift_mk _ _ _
  have hin (x : IntCyclic n) : F x ∈ killedBy RationalCircle n := by
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) x
    apply mem_killedBy.mpr
    change n • F (k : IntCyclic n) = 0
    rw [← map_nsmul]
    have he : n • (k : IntCyclic n) = 0 := by
      change n • QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) k = 0
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k,by change k * (n : ℤ) = n • k; rw [nsmul_eq_mul,mul_comm]⟩
    rw [he,map_zero]
  let f' := F.codRestrict _ hin
  refine AddEquiv.ofBijective f' ⟨?_,?_⟩
  · exact fun x y h => (QuotientAddGroup.injective_lift_iff _ _ _).mpr hker.symm (congrArg Subtype.val h)
  · intro y
    obtain ⟨m,hm⟩ := rationalCircle_torsion_repr hn (mem_killedBy.mp y.property)
    refine ⟨(m : IntCyclic n),Subtype.ext ?_⟩
    change F (m : IntCyclic n) = y.val
    rw [hF]
    exact hm

def killedSumEquiv {I : Type u} {A : Type v} [AddCommGroup A] (m : ℕ) :
    (⨁ _ : I, killedBy A m) ≃+ killedBy (I →₀ A) m := by
  classical
  let P : (⨁ _ : I, killedBy A m) →+ I →₀ A :=
    finsuppAddEquivDFinsupp.symm.toAddMonoidHom.comp (DirectSum.map (fun _ => (killedBy A m).subtype))
  have hP (x : (⨁ _ : I, killedBy A m)) (i : I) : P x i = (x i).val := by
    change (DFinsupp.toFinsupp (DirectSum.map (fun _ => (killedBy A m).subtype) x)) i = _
    rw [DFinsupp.toFinsupp_coe,DirectSum.map_apply]
    rfl
  have hin (x : (⨁ _ : I, killedBy A m)) : P x ∈ killedBy (I →₀ A) m := by
    apply mem_killedBy.mpr
    ext i
    rw [Finsupp.smul_apply,hP]
    exact mem_killedBy.mp (x i).property
  refine AddEquiv.ofBijective (P.codRestrict _ hin) ⟨?_,?_⟩
  · intro x y h
    have he : P x = P y := congrArg Subtype.val h
    apply DFinsupp.ext
    intro i
    exact Subtype.ext ((hP x i).symm.trans ((congrArg (fun z : I →₀ A => z i) he).trans (hP y i)))
  · intro v
    let g (x : A) : killedBy A m := if h : x ∈ killedBy A m then ⟨x,h⟩ else 0
    have hg0 : g 0 = 0 := by
      rw [show g 0 = ⟨0,(killedBy A m).zero_mem⟩ by unfold g; rw [dite_eq_left (killedBy A m).zero_mem]]
      rfl
    let x := (Finsupp.mapRange g hg0 v.val).toDFinsupp
    refine ⟨x,Subtype.ext ?_⟩
    change P x = v.val
    ext i
    rw [hP]
    change (g (v.val i)).val = v.val i
    have hi : v.val i ∈ killedBy A m := mem_killedBy.mpr (by
      have h := congrArg (fun z : I →₀ A => z i) (mem_killedBy.mp v.property)
      exact h)
    unfold g
    rw [dite_eq_left hi]

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev RationalDivisibleAtom := ℚ × RationalCircleCarrier

abbrev SmallDivisible (b : Cardinal.{u}) := b.ord.ToType →₀ ULift.{u} RationalDivisibleAtom

instance rationalCircleCarrier_divisibleInt : DivisibleBy RationalCircleCarrier ℤ :=
  divisibleByOfSMulRightSurj _ _ (fun {n} hn y => by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) y
    obtain ⟨z,hz⟩ := DivisibleBy.surjective_smul ℚ ℤ hn x
    change n • z = x at hz
    refine ⟨rationalCircleProject z,?_⟩
    change n • rationalCircleProject z = rationalCircleProject x
    rw [← map_zsmul,hz])

instance finsupp_divisibleInt {α : Type u} {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] :
    DivisibleBy (α →₀ D) ℤ := divisibleByOfSMulRightSurj (α →₀ D) ℤ (fun {n} hn a => by
  classical
  let f (x : D) := if x = 0 then 0 else DivisibleBy.div x n
  have hf : f 0 = 0 := by simp [f]
  refine ⟨Finsupp.mapRange f hf a,?_⟩
  ext i
  change n • f (a i) = a i
  by_cases hi : a i = 0
  · simp [f,hi]
  · simp [f,hi,DivisibleBy.div_cancel (a i) hn])

theorem rationalDivisibleAtom_countable : Countable RationalDivisibleAtom := by
  have : Countable RationalCircleCarrier :=
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))).countable
  infer_instance

theorem smallDivisible_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    Cardinal.mk (SmallDivisible b) = b := by
  have : Infinite b.ord.ToType :=
    Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType b).symm ▸ hb)
  have : Countable RationalDivisibleAtom := rationalDivisibleAtom_countable
  rw [Cardinal.mk_finsupp_of_infinite,Cardinal.mk_ord_toType]
  exact max_eq_left (Cardinal.mk_le_aleph0.trans hb)

def rationalOrderTag (n : ℕ) : RationalDivisibleAtom :=
  if n = 0 then (1,0) else (0,rationalCircleUnit n)

theorem rationalOrderTag_order (n : ℕ) : addOrderOf (rationalOrderTag n) = n := by
  by_cases h : n = 0
  · subst n
    apply addOrderOf_eq_zero_iff'.mpr
    intro k hk H
    have h₁ : (k : ℕ) • (1 : ℚ) = 0 := congrArg Prod.fst H
    simp [nsmul_eq_mul, Nat.ne_of_gt hk] at h₁
  · have hq : addOrderOf (rationalCircleUnit n) = n :=
      rationalCircleUnit_order (Nat.pos_of_ne_zero h)
    rw [rationalOrderTag,ite_eq_right h]
    let e : RationalCircleCarrier →+ RationalDivisibleAtom :=
      (0 : RationalCircleCarrier →+ ℚ).prod (AddMonoidHom.id _)
    have he : Function.Injective e := fun x y h => congrArg Prod.snd h
    exact (addOrderOf_injective e he _).trans hq

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u v w
namespace IU.Root.Ch17.JointGroups
noncomputable section

def independentSumIso {A : Type u} [AddCommGroup A] {S : Set (Submodule ℤ A)}
    (h : sSupIndep S) : (⨁ i : S, i.val.toAddSubgroup) ≃+ (sSup S).toAddSubgroup := by
  classical
  let F (i : S) : AddSubgroup A := i.val.toAddSubgroup
  have hi : iSupIndep F := (iSupIndep_map_orderIso_iff
    (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o Submodule ℤ A)).mp ((sSupIndep_iff S).mp h)
  let P : (⨁ i : S, F i) →+ A := DFinsupp.sumAddHom (fun i => (F i).subtype)
  have hr : P.range = (sSup S).toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      induction v using DirectSum.induction_on with
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | of i x =>
        change (DFinsupp.sumAddHom (fun i => (F i).subtype) (DFinsupp.single i x)) ∈ _
        rw [DFinsupp.sumAddHom_single]
        exact le_sSup i.property x.property
      | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · change sSup S ≤ AddSubgroup.toIntSubmodule P.range
      refine sSup_le (fun i hi x hx => ?_)
      exact ⟨DFinsupp.single ⟨i,hi⟩ (⟨x,hx⟩ : F ⟨i,hi⟩),DFinsupp.sumAddHom_single _ _ _⟩
  let E := AddEquiv.ofBijective P.rangeRestrict
    ⟨fun _ _ e => hi.dfinsuppSumAddHom_injective (congrArg Subtype.val e),P.rangeRestrict_surjective⟩
  exact E.trans (AddEquiv.addSubgroupCongr hr)

def cyclicSubgroupEquiv {A : Type u} [AddCommGroup A] (x : A) :
    IntCyclic (addOrderOf x) ≃+ AddSubgroup.zmultiples x :=
  let f := zmultiplesHom A x
  let e := f.rangeRestrict
  let h : AddSubgroup.zmultiples ((addOrderOf x : ℕ) : ℤ) = e.ker :=
    (additiveCyclicGenerator_kernel x).symm.trans f.ker_rangeRestrict.symm
  (QuotientAddGroup.liftEquiv _ f.rangeRestrict_surjective h).trans
    (AddEquiv.addSubgroupCongr (show f.range = AddSubgroup.zmultiples x from rfl))

def directSumComponentEquiv {I : Type u} {A : I → Type v} {B : I → Type w}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (f : ∀ i, A i ≃+ B i) :
    (⨁ i, A i) ≃+ ⨁ i, B i := by
  classical
  let g (i : I) := (f i).toAddMonoidHom
  exact AddEquiv.ofBijective (DirectSum.map g)
    ⟨(DirectSum.map_injective g).mpr (fun i => (f i).injective),
      (DirectSum.map_surjective g).mpr (fun i => (f i).surjective)⟩

def cyclicSumSubmoduleEquiv {A : Type u} [AddCommGroup A] {S : Set (Submodule ℤ A)}
    (hS : sSupIndep S) (x : S → A) (hx : ∀ i, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples (x i)) = i.val)
    (n : S → ℕ) (hn : ∀ i, addOrderOf (x i) = n i) :
    (⨁ i, IntCyclic (n i)) ≃+ (sSup S).toAddSubgroup := by
  let f (i : S) : IntCyclic (n i) ≃+ i.val.toAddSubgroup := by
    rw [← hn i]
    exact (cyclicSubgroupEquiv (x i)).trans (AddEquiv.addSubgroupCongr (congrArg Submodule.toAddSubgroup (hx i)))
  exact (directSumComponentEquiv f).trans (independentSumIso hS)

end
end IU.Root.Ch17.JointGroups

end

section

universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem divisible_extend_one {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] (S : AddSubgroup A) (f : S →+ D) (x : A) :
    ∃ (T : AddSubgroup A) (hT : S ≤ T) (g : T →+ D),
      x ∈ T ∧ ∀ a : S, g (AddSubgroup.inclusion hT a) = f a := by
  let m : ℤ →+ A := zmultiplesHom A x
  let E : AddSubgroup ℤ := S.comap m
  let J : Ideal ℤ := {
    carrier := (E : Set ℤ)
    zero_mem' := E.zero_mem
    add_mem' := E.add_mem
    smul_mem' := fun a y hy => by
      change a * y ∈ E
      rw [← Int.zsmul_eq_mul]
      exact E.zsmul_mem hy a }
  let n₀ : ℤ := Submodule.IsPrincipal.generator J
  have hn₀ : n₀ ∈ E :=
    show n₀ ∈ J from Submodule.IsPrincipal.generator_mem J
  let n : E := ⟨n₀,hn₀⟩
  have hrep (k : E) : ∃ a : ℤ, a • n = k := by
    have hk : (k : ℤ) ∈ J := k.property
    have hks : (k : ℤ) ∈ Ideal.span ({n₀} : Set ℤ) := by
      change (k : ℤ) ∈ Ideal.span ({Submodule.IsPrincipal.generator J} : Set ℤ)
      rw [Ideal.span_singleton_generator J]
      exact hk
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hks
    refine ⟨a,Subtype.ext ?_⟩
    change a • n₀ = (k : ℤ)
    exact (Int.zsmul_eq_mul a n₀).trans ha
  let fn : S := ⟨m n,n.property⟩
  have hfen : ∃ d : D, (n : ℤ) • d = f fn := by
    by_cases hz : (n : ℤ) = 0
    · refine ⟨0,?_⟩
      have hz' : fn = 0 := Subtype.ext (by change m (n : ℤ) = 0; rw [hz,map_zero])
      rw [hz',map_zero,smul_zero]
    · exact DivisibleBy.surjective_smul D ℤ hz (f fn)
  obtain ⟨d,hd⟩ := hfen
  have hcalc (k : E) : f ⟨m k,k.property⟩ = (k : ℤ) • d := by
    obtain ⟨a,ha⟩ := hrep k
    subst k
    have hf : (⟨m (↑(a • n) : ℤ),(a • n).property⟩ : S) = a • fn := by
      apply Subtype.ext
      change m (a • (n : ℤ)) = a • m (n : ℤ)
      exact map_zsmul _ _ _
    calc
      f ⟨m (↑(a • n) : ℤ),(a • n).property⟩ = f (a • fn) := congrArg f hf
      _ = a • f fn := map_zsmul f a fn
      _ = a • ((n : ℤ) • d) := congrArg (fun z : D => a • z) hd.symm
      _ = (a * (n : ℤ)) • d := (mul_zsmul d a (n : ℤ)).symm
      _ = (↑(a • n) : ℤ) • d := rfl
  let P : S × ℤ →+ A := S.subtype.coprod m
  let Q : S × ℤ →+ D := f.coprod (zmultiplesHom D d)
  have hinc : S ≤ P.range := fun a ha => ⟨(⟨a,ha⟩,0),by simp [P]⟩
  have hx : x ∈ P.range := ⟨(0,1),by simp [P,m]⟩
  have hk : P.ker ≤ Q.ker := by
    rintro ⟨a,k⟩ h
    have hp : (a : A) + m k = 0 := AddMonoidHom.mem_ker.mp h
    have he : m k = -(a : A) := eq_neg_of_add_eq_zero_right hp
    have hk' : k ∈ E := show m k ∈ S by rw [he]; exact S.neg_mem a.property
    have hs : (⟨m k,hk'⟩ : S) = -a := Subtype.ext he
    exact AddMonoidHom.mem_ker.mpr (by
      change f a + k • d = 0
      rw [← hcalc ⟨k,hk'⟩,hs,map_neg,add_neg_cancel])
  let e := QuotientAddGroup.liftEquiv P.ker P.rangeRestrict_surjective
    (show P.ker = P.rangeRestrict.ker from P.ker_rangeRestrict.symm)
  let g := (QuotientAddGroup.lift P.ker Q hk).comp e.symm.toAddMonoidHom
  have hg (a : S × ℤ) : g (P.rangeRestrict a) = Q a := by
    change QuotientAddGroup.lift P.ker Q hk (e.symm (P.rangeRestrict a)) = Q a
    rw [show P.rangeRestrict a = e (a : _ ⧸ P.ker) from rfl,
      e.symm_apply_apply, QuotientAddGroup.lift_mk]
  refine ⟨P.range,hinc,g,hx,?_⟩
  intro a
  rw [show AddSubgroup.inclusion hinc a = P.rangeRestrict (a,0) by
    apply Subtype.ext
    simp [P]]
  rw [hg]
  simp [Q]

end
end IU.Root.Ch17.JointGroups

end

section

universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def addGraph {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    (S : AddSubgroup A) (f : S →+ D) : AddSubgroup (A × D) :=
  (S.subtype.prod f).range

theorem addGraph_fst_injective {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    (S : AddSubgroup A) (f : S →+ D) :
    Function.Injective ((AddMonoidHom.fst A D).comp (addGraph S f).subtype) := by
  rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨a',rfl⟩⟩ h
  have he : a = a' := Subtype.ext h
  subst a'
  rfl

theorem divisible_extend_subgroup {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] (S : AddSubgroup A) (f : S →+ D) :
    ∃ g : A →+ D, ∀ a : S, g a = f a := by
  classical
  let fst := AddMonoidHom.fst A D
  let snd := AddMonoidHom.snd A D
  let Sg := addGraph S f
  let T : Set (AddSubgroup (A × D)) :=
    {K | Sg ≤ K ∧ Function.Injective (fst.comp K.subtype)}
  have hs : Sg ∈ T := ⟨le_rfl,addGraph_fst_injective S f⟩
  obtain ⟨K,_,hK⟩ := zorn_le_nonempty₀ T (by
    intro chain hc hdir c hc'
    have hmem {x : A × D} (hx : x ∈ sSup chain) : ∃ z ∈ chain, x ∈ z :=
      (AddSubgroup.mem_sSup_of_directedOn ⟨c,hc'⟩ hdir.directedOn).mp hx
    refine ⟨sSup chain,⟨(hc hc').1.trans (le_sSup hc'),?_⟩,fun z hz => le_sSup hz⟩
    intro x y h
    obtain ⟨X,hX,hx⟩ := hmem x.property
    obtain ⟨Y,hY,hy⟩ := hmem y.property
    obtain ⟨Z,hZ,hXZ,hYZ⟩ := hdir.directedOn X hX Y hY
    let x' : Z := ⟨x.val,hXZ hx⟩
    let y' : Z := ⟨y.val,hYZ hy⟩
    have he : x' = y' := (hc hZ).2 h
    exact Subtype.ext (congrArg (fun z : Z => z.val) he)) Sg hs
  have hbase : Sg ≤ K := hK.prop.1
  let p := fst.comp K.subtype
  let e : K ≃+ p.range := AddEquiv.ofBijective p.rangeRestrict
    ⟨fun x y h => hK.prop.2 (congrArg Subtype.val h),p.rangeRestrict_surjective⟩
  let g : p.range →+ D := snd.comp (K.subtype.comp e.symm.toAddMonoidHom)
  have g_pair (k : K) : g (p.rangeRestrict k) = k.val.2 := by
    exact congrArg (fun y : K => y.val.2) (e.symm_apply_apply k)
  have htop : p.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨L,hL,g',hx,hg'⟩ := divisible_extend_one p.range g x
    let Kg := addGraph L g'
    have hKK : K ≤ Kg := by
      intro k hk
      let kk : K := ⟨k,hk⟩
      refine ⟨AddSubgroup.inclusion hL (p.rangeRestrict kk),?_⟩
      change ((k.1,g' (AddSubgroup.inclusion hL (p.rangeRestrict kk))) : A × D) = k
      rw [hg',g_pair]
    have hKg : Kg ∈ T := ⟨hbase.trans hKK,addGraph_fst_injective L g'⟩
    have hm : Kg ≤ K := hK.le_of_ge hKg hKK
    have hgA : (x,g' ⟨x,hx⟩) ∈ K := hm ⟨⟨x,hx⟩,rfl⟩
    exact ⟨⟨(x,g' ⟨x,hx⟩),hgA⟩,rfl⟩
  let topIn : A →+ p.range := (AddMonoidHom.id A).codRestrict p.range
    (fun a => by rw [htop]; trivial)
  refine ⟨g.comp topIn,fun a => ?_⟩
  have hP : ((a : A),f a) ∈ K := hbase ⟨a,rfl⟩
  let k : K := ⟨((a : A),f a),hP⟩
  have he : topIn a = p.rangeRestrict k := Subtype.ext rfl
  change g (topIn a) = f a
  rw [he,g_pair]

theorem divisible_additive_extension {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] {B : Type u} [AddCommGroup B] (e : A →+ B) (he : Function.Injective e)
    (f : A →+ D) : ∃ g : B →+ D, ∀ x, g (e x) = f x := by
  let m := AddEquiv.ofBijective e.rangeRestrict
    ⟨fun x y h => he (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
  obtain ⟨g,hg⟩ := divisible_extend_subgroup e.range (f.comp m.symm.toAddMonoidHom)
  refine ⟨g,fun x => ?_⟩
  change g (m x).val = f x
  simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,m.symm_apply_apply] using hg (m x)

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem freeQuotient_section {A I : Type u} [AddCommGroup A] (p : A →+ (I →₀ ℤ))
    (hp : Function.Surjective p) : ∃ s : (I →₀ ℤ) →+ A, ∀ y, p (s y) = y := by
  classical
  choose x hx using fun i : I => hp (Finsupp.single i 1)
  let s := Finsupp.liftAddHom (fun i => zmultiplesHom A (x i))
  have he : p.comp s = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro i k
    change p (s (Finsupp.single i k)) = Finsupp.single i k
    rw [show s (Finsupp.single i k) = k • x i from Finsupp.liftAddHom_apply_single _ _ _,
      map_zsmul,hx]
    change k • (Finsupp.singleAddHom i) (1 : ℤ) = Finsupp.single i k
    rw [← map_zsmul,zsmul_eq_mul,mul_one]
    rfl
  exact ⟨s,DFunLike.congr_fun he⟩

def splitAbelianQuotient {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (s : B →+ A) (hs : ∀ y, p (s y) = y) : (p.ker × B) ≃+ A where
  toFun x := x.1.val + s x.2
  invFun a := (⟨a - s (p a),AddMonoidHom.mem_ker.mpr
    (by rw [map_sub,hs,sub_self])⟩,p a)
  left_inv := by
    rintro ⟨a,b⟩
    have hA : p a.val = 0 := AddMonoidHom.mem_ker.mp a.property
    have he : p (a.val + s b) = b := by rw [map_add,hA,hs,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a.val + s b - s (p (a.val + s b)) = a.val
      rw [he,add_sub_cancel_right]
    · exact he
  right_inv := fun a => sub_add_cancel _ _
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change a.val + c.val + s (b+d) = (a.val+s b)+(c.val+s d)
    rw [map_add,add_add_add_comm]

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

instance rationalCircleFinsuppDiv (I : Type u) : DivisibleBy (I →₀ RationalCircle) ℤ :=
  divisibleByOfSMulRightSurj _ _ (fun {n} hn w => by
    classical
    let f (x : RationalCircle) := if x = 0 then 0 else DivisibleBy.div x n
    have hf : f 0 = 0 := by simp [f]
    refine ⟨Finsupp.mapRange f hf w,?_⟩
    ext i
    change n • f (w i) = w i
    by_cases hi : w i = 0
    · simp [f,hi]
    · simp [f,hi,DivisibleBy.div_cancel (w i) hn])

theorem prime_bounded_split {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hk : ∀ x : A, (p^(n+1) : ℕ) • x = 0) :
    ∃ (I : Type u) (K : AddSubgroup A),
      Nonempty ((K × (⨁ _ : I, IntCyclic (p^(n+1)))) ≃+ A) ∧
      Cardinal.mk I ≤ Cardinal.mk A ∧ (∀ x : K, (p^n : ℕ) • x = 0) := by
  classical
  obtain ⟨S,hS,hs,hpA⟩ := prime_bounded_high_basis hp n hk
  choose x horder hx using fun i : S => hs i.val i.property
  have hi : Cardinal.mk S ≤ Cardinal.mk A := Cardinal.mk_le_of_injective (f:=x)
    (fun i j e => Subtype.ext ((hx i).symm.trans
      ((congrArg cyclicSubmodule e).trans (hx j))))
  let U := (sSup S).toAddSubgroup
  let m := p^(n+1)
  let E := cyclicSumSubmoduleEquiv hS x hx (fun _ => m) horder
  let F : (⨁ _ : S, IntCyclic m) ≃+ killedBy (S →₀ RationalCircle) m :=
    (directSumComponentEquiv (fun _ : S => circleCyclicEquiv (pow_pos hp.pos _))).trans (killedSumEquiv m)
  let J := E.symm.trans F
  let e : U →+ S →₀ RationalCircle := (killedBy (S →₀ RationalCircle) m).subtype.comp J.toAddMonoidHom
  obtain ⟨v,hv⟩ := divisible_extend_subgroup U e
  have hvK (a : A) : v a ∈ killedBy (S →₀ RationalCircle) m := mem_killedBy.mpr (by
    rw [← map_nsmul]
    exact congrArg v (hk a) |>.trans (map_zero v))
  let r : A →+ U := J.symm.toAddMonoidHom.comp (v.codRestrict _ hvK)
  have hr (z : U) : r z.val = z := by
    change J.symm ⟨v z.val,hvK z.val⟩ = z
    have hj : (⟨v z.val,hvK z.val⟩ : killedBy (S →₀ RationalCircle) m) = J z :=
      Subtype.ext (hv z)
    rw [hj,J.symm_apply_apply]
  let B := splitAbelianQuotient r U.subtype hr
  refine ⟨S,r.ker,⟨(AddEquiv.prodCongr (AddEquiv.refl _) E).trans B⟩,hi,?_⟩
  intro a
  have hp' : (p^n : ℕ) • a.val ∈ U := hpA a.val
  have hzero : r a.val = 0 := AddMonoidHom.mem_ker.mp a.property
  have hh := hr ⟨(p^n : ℕ) • a.val,hp'⟩
  change r ((p^n : ℕ) • a.val) = ⟨(p^n : ℕ) • a.val,hp'⟩ at hh
  rw [map_nsmul,hzero,smul_zero] at hh
  exact Subtype.ext (congrArg (fun z : U => z.val) hh.symm)

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem coprime_killed_split {A : Type u} [AddCommGroup A] {m n : ℕ}
    (hmn : Nat.Coprime m n) (h : ∀ x : A, (m*n : ℕ) • x = 0) :
    Nonempty ((killedBy A m × killedBy A n) ≃+ A) := by
  let a := Int.gcdA (m : ℤ) (n : ℤ)
  let b := Int.gcdB (m : ℤ) (n : ℤ)
  have hab : a * (m : ℤ) + b * (n : ℤ) = 1 := by
    simpa [a,b,mul_comm,Int.gcd_natCast_natCast,hmn.gcd_eq_one] using
      (Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)).symm
  have htotal (x : A) : b • (n • x) + a • (m • x) = x := by
    rw [← natCast_zsmul,← natCast_zsmul,smul_smul,smul_smul,← add_zsmul,add_comm,hab,one_zsmul]
  let project (x : A) : killedBy A m × killedBy A n :=
    (⟨b • (n • x),mem_killedBy.mpr (by
      rw [← natCast_zsmul,← natCast_zsmul,smul_comm (m : ℤ) b,smul_smul (m : ℤ) (n : ℤ),
        ← Nat.cast_mul, natCast_zsmul,h,smul_zero])⟩,
    ⟨a • (m • x),mem_killedBy.mpr (by
      rw [← natCast_zsmul,← natCast_zsmul,smul_comm (n : ℤ) a,smul_smul (n : ℤ) (m : ℤ),
        ← Nat.cast_mul,mul_comm n m,natCast_zsmul,h,smul_zero])⟩)
  refine ⟨{
    toFun := fun x => x.1.val+x.2.val
    invFun := project
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      change x.val + z.val + (y.val + w.val) = x.val + y.val + (z.val + w.val)
      exact add_add_add_comm _ _ _ _
    left_inv := ?_
    right_inv := htotal }⟩
  rintro ⟨x,y⟩
  have hx := mem_killedBy.mp x.property
  have hy := mem_killedBy.mp y.property
  apply Prod.ext
  · apply Subtype.ext
    change b • (n • (x.val+y.val)) = x.val
    rw [nsmul_add,hy,add_zero]
    simpa only [hx,smul_zero,add_zero] using htotal x.val
  · apply Subtype.ext
    change a • (m • (x.val+y.val)) = y.val
    rw [nsmul_add,hx,zero_add]
    simpa only [hy,smul_zero,zero_add] using htotal y.val

end
end IU.Root.Ch17.JointGroups

end

section

open scoped DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def sumCyclicEquivProd {I J : Type u} (n : I → ℕ) (m : J → ℕ) :
    (⨁ i : I ⊕ J, IntCyclic (Sum.elim n m i)) ≃+
    (⨁ i : I, IntCyclic (n i)) × (⨁ j : J, IntCyclic (m j)) := by
  classical
  let A := (⨁ i : I, IntCyclic (n i))
  let B := (⨁ j : J, IntCyclic (m j))
  let C := (⨁ i : I ⊕ J, IntCyclic (Sum.elim n m i))
  let l : A →+ C := DirectSum.toAddMonoid
    (fun i => DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (Sum.inl i))
  let r : B →+ C := DirectSum.toAddMonoid
    (fun j => DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (Sum.inr j))
  let d (i : I ⊕ J) : IntCyclic (Sum.elim n m i) →+ A × B :=
    match i with
    | Sum.inl j => (AddMonoidHom.inl A B).comp (DirectSum.of (fun i => IntCyclic (n i)) j)
    | Sum.inr j => (AddMonoidHom.inr A B).comp (DirectSum.of (fun j => IntCyclic (m j)) j)
  let f : C →+ (A × B) := DirectSum.toAddMonoid d
  have h₁ : f.comp l = AddMonoidHom.inl A B := by
    apply DirectSum.addHom_ext
    intro j y
    change f (l (DirectSum.of (fun i => IntCyclic (n i)) j y)) = _
    rw [show l (DirectSum.of (fun i => IntCyclic (n i)) j y) =
      DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl j) y from DirectSum.toAddMonoid_of _ _ _]
    change DirectSum.toAddMonoid d (DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl j) y) = _
    exact DirectSum.toAddMonoid_of d (Sum.inl j) y
  have h₂ : f.comp r = AddMonoidHom.inr A B := by
    apply DirectSum.addHom_ext
    intro j y
    change f (r (DirectSum.of (fun i => IntCyclic (m i)) j y)) = _
    rw [show r (DirectSum.of (fun i => IntCyclic (m i)) j y) =
      DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr j) y from DirectSum.toAddMonoid_of _ _ _]
    change DirectSum.toAddMonoid d (DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr j) y) = _
    exact DirectSum.toAddMonoid_of d (Sum.inr j) y
  let g := l.coprod r
  have hleft : g.comp f = AddMonoidHom.id C := by
    apply DirectSum.addHom_ext
    intro i y
    change g (DirectSum.toAddMonoid d (DirectSum.of _ i y)) = _
    rw [DirectSum.toAddMonoid_of]
    cases i with
    | inl i =>
      change l (DirectSum.of (fun j => IntCyclic (n j)) i y) + r 0 =
        DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl i) y
      rw [map_zero,add_zero]
      exact DirectSum.toAddMonoid_of _ _ _
    | inr i =>
      change l 0 + r (DirectSum.of (fun j => IntCyclic (m j)) i y) =
        DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr i) y
      rw [map_zero,zero_add]
      exact DirectSum.toAddMonoid_of _ _ _
  exact { f with
    invFun := g
    left_inv := DFunLike.congr_fun hleft
    right_inv := fun (u,v) => by
      change f (l u + r v) = (u,v)
      rw [map_add,show f (l u) = (u,0) from DFunLike.congr_fun h₁ u,
        show f (r v) = (0,v) from DFunLike.congr_fun h₂ v]
      simp }

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def CyclicDecompAt (A : Type u) [AddCommGroup A] (b : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (ord : I → ℕ), Cardinal.mk I ≤ b ∧ Nonempty ((⨁ i, IntCyclic (ord i)) ≃+ A)

theorem cyclicDecompAt_congr {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {b : Cardinal.{u}} (e : A ≃+ B) : CyclicDecompAt A b → CyclicDecompAt B b := by
  rintro ⟨I,ord,hI,⟨f⟩⟩
  exact ⟨I,ord,hI,⟨f.trans e⟩⟩

theorem cyclicDecompAt_prod {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hA : CyclicDecompAt A b) (hB : CyclicDecompAt B b) :
    CyclicDecompAt (A × B) b := by
  obtain ⟨I,n,hi,⟨ei⟩⟩ := hA
  obtain ⟨J,m,hj,⟨ej⟩⟩ := hB
  refine ⟨I ⊕ J,Sum.elim n m,?_,⟨(sumCyclicEquivProd n m).trans (AddEquiv.prodCongr ei ej)⟩⟩
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hi hj).trans_eq (Cardinal.add_eq_self hb)

theorem cyclicDecompAt_subsingleton (A : Type u) [AddCommGroup A] [Subsingleton A] (b : Cardinal.{u}) :
    CyclicDecompAt A b :=
  ⟨PEmpty, PEmpty.elim, by simp,
    ⟨AddEquiv.ofBijective (0 : (⨁ i : PEmpty.{u+1}, IntCyclic (PEmpty.elim i)) →+ A)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩

theorem prime_power_cyclicDecompAt {p : ℕ} (hp : p.Prime) (n : ℕ) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (A : Type u) [AddCommGroup A] (hA : Cardinal.mk A ≤ b) (hk : ∀ x : A, (p^n : ℕ) • x = 0) :
    CyclicDecompAt A b := by
  induction n generalizing A with
  | zero =>
    have ht (x : A) : x = 0 := by simpa only [pow_zero,one_nsmul] using hk x
    let : Subsingleton A := ⟨fun x y => (ht x).trans (ht y).symm⟩
    exact cyclicDecompAt_subsingleton A b
  | succ n ih =>
    obtain ⟨I,K,⟨e⟩,hi,hK⟩ := prime_bounded_split hp n hk
    have hK' : Cardinal.mk K ≤ b := (Cardinal.mk_subtype_le _).trans hA
    have h₁ : CyclicDecompAt K b := ih K hK' hK
    have h₂ : CyclicDecompAt (⨁ _ : I, IntCyclic (p^(n+1))) b :=
      ⟨I,fun _ => p^(n+1),hi.trans hA,⟨AddEquiv.refl _⟩⟩
    exact cyclicDecompAt_congr e (cyclicDecompAt_prod hb h₁ h₂)

/-- Peel one fixed prime from a positive exponent until the remainder is coprime.
This is a proof by decreasing positive factors, not a factorization API or a
hypothesis about the additive group. -/
private theorem positive_prime_power_remainder {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ k m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpn : p ∣ n
    · obtain ⟨m, hm⟩ := hpn
      have hm0 : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro hmz
        rw [hm, hmz, mul_zero] at hn
        exact (Nat.lt_irrefl 0) hn
      have hmn : m < n := by
        calc
          m = 1 * m := (one_mul _).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
          _ = n := hm.symm
      obtain ⟨k, q, hq, hnq, he⟩ := ih m hmn hm0
      refine ⟨k + 1, q, hq, hnq, ?_⟩
      calc
        n = p * m := hm
        _ = p * (p ^ k * q) := congrArg (fun t => p * t) he
        _ = p ^ (k + 1) * q := by rw [pow_succ', mul_assoc]
    · exact ⟨0, n, hn, hpn, by rw [pow_zero, one_mul]⟩

theorem bounded_torsion_cyclicDecompAt (n : ℕ) (hn : 0 < n) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (A : Type u) [AddCommGroup A] (hA : Cardinal.mk A ≤ b) (hk : ∀ x : A, n • x = 0) :
    CyclicDecompAt A b := by
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      have ht (x : A) : x = 0 := by simpa only [one_nsmul] using hk x
      let : Subsingleton A := ⟨fun x y => (ht x).trans (ht y).symm⟩
      exact cyclicDecompAt_subsingleton A b
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, m, hm, hpm, he⟩ := positive_prime_power_remainder hp hn
      have hk0 : k ≠ 0 := by
        intro hkz
        have hnm : n = m := by simpa only [hkz, pow_zero, one_mul] using he
        exact hpm (hnm ▸ hpn)
      have hp1 : 1 < p ^ k := hp.one_lt.trans_le (Nat.le_self_pow hk0 p)
      have hmn : m < n := by
        calc
          m = 1 * m := (one_mul _).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hp1 hm
          _ = n := he.symm
      have hcop : Nat.Coprime (p ^ k) m :=
        Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpm)
      have hkill : ∀ x : A, (p ^ k * m : ℕ) • x = 0 := by
        rw [← he]
        exact hk
      obtain ⟨E⟩ := coprime_killed_split hcop hkill
      have ep : CyclicDecompAt (killedBy A (p ^ k)) b :=
        prime_power_cyclicDecompAt hp k hb _ ((Cardinal.mk_subtype_le _).trans hA)
          (fun x => Subtype.ext (mem_killedBy.mp x.property))
      have em : CyclicDecompAt (killedBy A m) b :=
        ih m hmn hm (killedBy A m) ((Cardinal.mk_subtype_le _).trans hA)
          (fun x => Subtype.ext (mem_killedBy.mp x.property))
      exact cyclicDecompAt_congr E (cyclicDecompAt_prod hb ep em)

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.bounded_torsion_cyclicDecompAt
