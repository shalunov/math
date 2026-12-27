import IU1077FiniteStokes
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

variable {x : E}

def rep (x : E) (v : V) (q : E ⧸ v.K) :=
  (Quotient.mk (MulAction.orbitRel (zpowers x) (E ⧸ v.K)) q).out

theorem orbit_exists (h : IsOfFinOrder x) (v : V) (q : E ⧸ v.K) :
    ∃ n : ℕ, (x^n) • rep x v q = q := by
  have he : Quotient.mk (MulAction.orbitRel (zpowers x) (E ⧸ v.K)) q =
      Quotient.mk _ (rep x v q) := (Quotient.out_eq _).symm
  obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
  obtain ⟨n,hn⟩ := h.mem_powers_iff_mem_zpowers.mpr u.property
  change x^n = u.val at hn
  exact ⟨n,by rw [hn]; exact hu⟩

theorem rep_eq (v : V) (q : E ⧸ v.K) :
    rep x v (x • q) = rep x v q := by
  unfold rep
  apply congrArg Quotient.out
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨x,mem_zpowers x⟩,rfl⟩))

def phase (h : IsOfFinOrder x) (v : V) (q : E ⧸ v.K) : ZMod (orderOf x) :=
  (orbit_exists h v q).choose

theorem phase_step (h : IsOfFinOrder x) (hs : x ∈ Seed) (v : V) (q : E ⧸ v.K) :
    phase h v (x • q) = phase h v q + 1 := by
  let m := (orbit_exists h v (x • q)).choose
  let n := (orbit_exists h v q).choose
  have hm : (x^m) • rep x v q = x • q := by
    rw [← rep_eq (x := x) v q]; exact (orbit_exists h v (x • q)).choose_spec
  have hn : (x^(n+1)) • rep x v q = x • q := by
    rw [pow_succ',mul_smul,show (x^n) • rep x v q = q from (orbit_exists h v q).choose_spec]
  have hu : (x^m)⁻¹*x^(n+1) ∈ Seed := Seed.mul_mem
    (Seed.inv_mem (Seed.pow_mem hs _)) (Seed.pow_mem hs _)
  have he : ((x^m)⁻¹*x^(n+1)) • rep x v q = rep x v q := by
    rw [mul_smul,hn,← hm,inv_smul_smul]
  obtain ⟨u,heq⟩ := QuotientGroup.mk_surjective (rep x v q)
  rw [← heq] at he
  have hw := inv_mul_eq_one.mp (seed_free (v := v) le_rfl hu he)
  change (m : ZMod (orderOf x)) = n + 1
  rw [← Nat.cast_succ,ZMod.natCast_eq_natCast_iff]
  exact pow_eq_pow_iff_modEq.mp hw

def clock (h : IsOfFinOrder x) (v : V) (g : E) :=
  phase h v (QuotientGroup.mk g)

theorem tick (h : IsOfFinOrder x) (hs : x ∈ Seed) (v : V) (g : E) :
    clock h v (x*g) = clock h v g + 1 :=
  phase_step h hs v (QuotientGroup.mk g)

theorem ticks (h : IsOfFinOrder x) (hs : x ∈ Seed) (v : V) (g : E) (n : ℕ) :
    clock h v (x^n*g) = clock h v g + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,tick h hs,ih,Nat.cast_succ,add_assoc]

theorem clock_shift (h : IsOfFinOrder x) (v : V) (g : E) {u} (hu : u ∈ v.K) :
    clock h v (g*u) = clock h v g :=
  congrArg (phase h v) (Eq.symm (QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])))

end Straight

end
end IU1077.Cap.Development
