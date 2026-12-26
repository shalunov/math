import IU1077Boundary
import Mathlib.LinearAlgebra.FreeModule.PID

set_option autoImplicit false
open scoped Classical
namespace IU1077.Integral
noncomputable section
open Function Set Submodule.IsPrincipal

abbrev Lattice := ℕ →₀ ℤ

/-- Projection of the elements of K supported in [0,n] on their last coordinate. -/
def pivot (K : AddSubgroup Lattice) (n : ℕ) : Ideal ℤ where
  carrier := {z | ∃ v : K, (∀ m, n < m → v.val m = 0) ∧ v.val n = z}
  zero_mem' := ⟨0,fun _ _ => rfl,rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v, fun m hm => by simp [hu m hm,hv m hm],rfl⟩
  smul_mem' := by
    rintro r _ ⟨v,hv,rfl⟩
    exact ⟨r • v, fun m hm => by simp [hv m hm], by simp⟩

variable (K : AddSubgroup Lattice)
def indices : Set ℕ := {n | generator (pivot K n) ≠ 0}
def col (n : ℕ) : K := (show ∃ v : K, (∀ m, n < m → v.val m = 0) ∧
  v.val n = generator (pivot K n) from generator_mem (pivot K n)).choose

theorem col_properties (n : ℕ) :
    (∀ m, n < m → (col K n).val m = 0) ∧
    (col K n).val n = generator (pivot K n) :=
  (show ∃ v : K, (∀ m, n < m → v.val m = 0) ∧
    v.val n = generator (pivot K n) from generator_mem (pivot K n)).choose_spec

def expand : (indices K →₀ ℤ) →+ K :=
  Finsupp.liftAddHom (fun n => zmultiplesHom _ (col K n.val))

theorem expand_inj : Injective (expand K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra h
  obtain ⟨n,hn,hmax⟩ := a.support.exists_max_image Subtype.val (Finsupp.support_nonempty_iff.mpr h)
  have hcoord := congrArg (fun v : K => v.val n.val) ha
  have hval : (expand K a).val n.val =
      ∑ j ∈ a.support, a j * (col K j.val).val n.val := by
    unfold expand
    rw [Finsupp.liftAddHom_apply,Finsupp.sum]
    simp [zmultiplesHom_apply]
  change (expand K a).val n.val = 0 at hcoord
  rw [hval,Finset.sum_eq_single_of_mem n hn, (col_properties K n.val).2] at hcoord
  · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hn) n.property) hcoord
  intro j hj hne
  rw [(col_properties K j.val).1 n.val (lt_of_le_of_ne (hmax j hj)
    (fun e => hne (Subtype.ext e))),mul_zero]

theorem expand_hits (n : ℕ) (v : K) (hv : ∀ m, n ≤ m → v.val m = 0) :
    ∃ a, expand K a = v := by
  induction n generalizing v with
  | zero =>
    exact ⟨0, (map_zero _).trans (Subtype.ext (Finsupp.ext fun m => (hv m (Nat.zero_le _)).symm))⟩
  | succ n ih =>
    by_cases hn : v.val n = 0
    · apply ih v
      intro m hm
      rcases hm.eq_or_lt with rfl|h
      · exact hn
      exact hv m h
    obtain ⟨z,hz⟩ := (mem_iff_generator_dvd (pivot K n)).mp
      (show v.val n ∈ pivot K n from ⟨v,hv,rfl⟩)
    have hi : n ∈ indices K := fun he => hn (hz.trans (by rw [he,zero_mul]))
    let w := v - z • col K n
    have hw : ∀ m, n ≤ m → w.val m = 0 := by
      intro m hm
      rcases hm.eq_or_lt with rfl|h
      · simp [w,(col_properties K n).2,hz,mul_comm]
      simp [w,hv m h,(col_properties K n).1 m h]
    obtain ⟨a,ha⟩ := ih w hw
    refine ⟨a + Finsupp.single ⟨n,hi⟩ z,?_⟩
    rw [map_add,ha]
    unfold expand
    rw [Finsupp.liftAddHom_apply_single,zmultiplesHom_apply]
    exact sub_add_cancel _ _

theorem expand_onto : Surjective (expand K) := by
  intro v
  obtain ⟨n,hn⟩ := v.val.support.finite_toSet.bddAbove
  exact expand_hits K (n+1) v fun m hm => by
    by_contra h
    exact Nat.not_lt_of_le (hn (Finsupp.mem_support_iff.mpr h)) hm

def basis : K ≃+ (indices K →₀ ℤ) :=
  (AddEquiv.ofBijective (expand K) ⟨expand_inj K,expand_onto K⟩).symm

end
end IU1077.Integral
