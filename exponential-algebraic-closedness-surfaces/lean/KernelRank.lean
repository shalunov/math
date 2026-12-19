module
public import PassFour
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open Algebra MvPolynomial Cardinal

variable {ι S T : Type} [CommRing S] [IsDomain S] [CommRing T]
  [Algebra ℂ S] [Algebra ℂ T]

/-- A nonzero element killed by a specialization is transcendental
over lifts of an independent family in its image. -/
theorem independent_kernel (φ : S →ₐ[ℂ] T) (x : ι → S)
    (hx : AlgebraicIndependent ℂ (φ ∘ x)) {a : S} (hn : a ≠ 0) (ha : φ a = 0) :
    AlgebraicIndependent ℂ (fun o : Option ι => o.elim a x) := by
  have hx' := AlgebraicIndependent.of_comp φ hx
  refine AlgebraicIndependent.option_iff.mpr ⟨hx',?_⟩
  intro h
  obtain ⟨r,hr,b,hb⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  obtain ⟨P,rfl⟩ := hx'.aevalEquiv.surjective r
  change ((hx'.aevalEquiv P : adjoin ℂ (range x)) : S) = a*b at hb
  rw [hx'.aevalEquiv_apply_coe] at hb
  have h0 := congrArg φ hb
  rw [comp_aeval_apply,map_mul,ha,zero_mul] at h0
  have he := hx.eq_zero_of_aeval_eq_zero P h0
  exact hr (by rw [he,map_zero])

omit [IsDomain S] in
theorem kernel_prime [UniqueFactorizationMonoid S] [IsDomain T]
    (φ : S →ₐ[ℂ] T) {a : S} (hn : a ≠ 0) (ha : φ a = 0) :
    ∃ p : S, Prime p ∧ φ p = 0 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a h => exact ((h.map φ).ne_zero ha).elim
  | h₃ a p h hp ih =>
    rw [map_mul] at ha
    rcases mul_eq_zero.mp ha with he|he
    · exact ⟨p,hp,he⟩
    · exact ih h he

/-- A height-one evaluation kernel, proved by lifting through two
proper prime quotients and comparing transcendence degrees. -/
theorem single_equation [UniqueFactorizationMonoid S] [IsDomain T]
    (φ : S →ₐ[ℂ] T) {n : ℕ} (x : Fin n → S)
    (hx : AlgebraicIndependent ℂ (φ ∘ x)) (hr : trdeg ℂ S ≤ (n:Cardinal)+1)
    (hne : ¬ Function.Injective φ) :
    ∃ p : S, Prime p ∧ ∀ g, φ g = 0 ↔ p ∣ g := by
  rw [injective_iff_map_eq_zero] at hne
  push Not at hne
  obtain ⟨a,ha,hn⟩ := hne
  obtain ⟨p,hp,hp0⟩ := kernel_prime φ hn ha
  refine ⟨p,hp,fun g => ⟨fun hg => ?_,fun he =>
    (zero_dvd_iff.mp (hp0 ▸ map_dvd φ he : 0 ∣ φ g))⟩⟩
  by_contra h
  let I := Ideal.span ({p} : Set S)
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let q := Ideal.Quotient.mkₐ ℂ I
  let ψ : S ⧸ I →ₐ[ℂ] T := Ideal.Quotient.liftₐ I φ (by
    intro z hz
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul,hp0,zero_mul])
  have he : ψ ∘ (q ∘ x) = φ ∘ x := rfl
  have hg' : q g ≠ 0 := fun h0 =>
    h (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hp' : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton p))
  have hi := independent_kernel ψ (q ∘ x) (he.symm ▸ hx) hg' (show ψ (q g) = 0 from hg)
  let z := fun o : Option (Fin n) => o.elim g x
  have hz : AlgebraicIndependent ℂ (q ∘ z) := by
    have H : q ∘ z = fun o : Option (Fin n) => o.elim (q g) (q ∘ x) := by
      funext o; cases o <;> rfl
    rwa [H]
  have hc := (independent_kernel q z hz hp.ne_zero hp').cardinalMk_le_trdeg.trans hr
  rw [mk_option,mk_option,mk_fin] at hc
  have : n + 1 + 1 ≤ n + 1 := by exact_mod_cast hc
  omega
end EAC.ResultI
end
