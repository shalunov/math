import IU1077ForceResidue
import IU1077ShiftedPower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

include h
theorem solve_normalized {H : Subgroup Seed} {K : Subgroup L.Q}
    (le : K ≤ H.map L.π) (inf : Infinite K) (nc : ¬ IsCyclic K)
    (s : Letter) (norm : L.π s.val ∈ normalizer K)
    {m : ℕ} (big : 1 < m) (hm : (L.π s.val)^m ∈ H.map L.π) (R : ℕ) :
    ∃ a ∈ H, Eligible (identify L s a) ∧ keeps L (identify L s a) (seedWords.ball R) := by
  let x := L.π s.val
  obtain ⟨N,g⟩ := fillings_in_cosets h inf nc x R m
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+m+3)
  have cop : p.Coprime m := pr.coprime_iff_not_dvd.mpr fun e =>
    (show m < p by omega).not_ge (Nat.le_of_dvd (by omega) e)
  obtain ⟨i,hi,d⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop big
  obtain ⟨v,hv,_,b⟩ := g i hi
  obtain ⟨a,ha,e⟩ := power_residue le norm hv hm d
  refine ⟨a,ha,?_⟩
  have eq : identify L s a = L.add {(v*x^i)^p} := by
    rw [identify,e,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  rw [eq]
  exact b p (by omega) pr (pr.odd_of_ne_two (by omega))

theorem normal_size {K : Subgroup L.Q} [K.Normal] (ne : K ≠ ⊥) :
    Infinite K ∧ ¬ IsCyclic K := by
  obtain ⟨⟨x,hx⟩,nx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  have nz : x ≠ 1 := fun e => nx (Subtype.ext e)
  have inf : Infinite K := Set.infinite_coe_iff.mpr ((h.conjugates x nz).mono (by
    rintro _ ⟨g,rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ hx _))
  refine ⟨inf,?_⟩
  intro c
  obtain ⟨δ,d⟩ := h.hyperbolic
  obtain ⟨w,hw,t⟩ := (metric L).infinite_member d inf
  have nw : w ≠ 1 := fun ew => t (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by rw [pow_one,ew]⟩)
  have incl : K ≤ axisGroup w := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val ((IsCyclic.isMulCommutative (α := K)).is_comm.comm
        (⟨y,hy⟩ : K) ⟨w,hw⟩))
  apply h.conjugates w nw
  apply (Set.finite_singleton w).subset
  rintro _ ⟨b,rfl⟩
  have cb : MulAut.conj b w ∈ K :=
    Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ hw _
  have z := no_cross h t (incl hw) nw (incl cb)
  change b*w*b⁻¹ = w
  rw [mem_centralizer_singleton_iff.mp z,mul_inv_cancel_right]
end
end IU1077.Cap.Filling
