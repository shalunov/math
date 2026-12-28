module
public import EACTightCyclotomic2A

/-!
# Theorem 2A. A bounded-order decomposition of rational torsion relations

The elementary Vandermonde argument below groups equal powers even if
the terms have repeated values or some coefficients vanish. For m
rational terms the bound m! is sufficient.
-/
@[expose] public section
noncomputable section
open Set
namespace EAC.Theorem2A
variable {κ K : Type}

theorem vandermonde_groups [Field K] [DecidableEq K] (s : Finset κ) (c z : κ → K)
    (h : ∀ k < s.card, (∑ i ∈ s, c i * z i ^ k) = 0)
    (w : K) : (∑ i ∈ s with z i = w, c i) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases he : ∀ i ∈ s, z i = w
    · rw [Finset.filter_true_of_mem he]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact Finset.sum_empty
      simpa using h 0 (Finset.card_pos.mpr hs)
    push Not at he
    obtain ⟨a,ha,hw⟩ := he
    let d (i : κ) := c i * (z i - z a)
    have hd (k : ℕ) (hk : k < (s.erase a).card) :
        (∑ i ∈ s.erase a, d i * z i ^ k) = 0 := by
      rw [Finset.card_erase_of_mem ha] at hk
      have hb : (∑ i ∈ s, d i * z i ^ k) = 0 := by
        calc
          _ = ∑ i ∈ s, (c i * z i ^ (k+1) - c i * z i ^ k * z a) :=
            Finset.sum_congr rfl fun i _ => by unfold d; rw [pow_succ]; ring
          _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.sum_mul,
            h (k+1) (by omega),h k (by omega),zero_mul,sub_zero]
      have h0 : d a = 0 := by simp [d]
      simpa only [h0,zero_mul,add_zero] using
        (Finset.sum_erase_add s (fun i => d i * z i ^ k) ha).trans hb
    have hv := ih _ (Finset.erase_ssubset ha) d hd
    have hnot : a ∉ s.filter (fun i => z i = w) := fun h' => hw (Finset.mem_filter.mp h').2
    rw [Finset.filter_erase,Finset.erase_eq_of_notMem hnot] at hv
    apply (mul_eq_zero.mp (show (∑ i ∈ s with z i = w, c i) * (w - z a) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr hw.symm)
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2]).trans hv

theorem rational_torsion_group (s : Finset κ) (c : κ → ℚ) {z : κ → ℂ}
    (hz : ∀ i ∈ s, TorsionNumber (z i)) (h : (∑ i ∈ s, (c i : ℂ) * z i) = 0)
    (w : ℂ) [DecidableEq ℂ] :
    (∑ i ∈ s with z i ^ s.card.factorial = w, (c i : ℂ) * z i) = 0 := by
  obtain ⟨N,hN,hzN⟩ := common_power s hz
  obtain ⟨a,ha⟩ := coprime_progression s.card hN
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : a.Coprime N := by simpa using ha 0 (Finset.card_pos.mpr hs)
  refine (rational_power_relation _ c hN (fun i hi => hzN i (Finset.mem_filter.mp hi).1)
    hc).mp ?_
  refine vandermonde_groups s (fun i => (c i : ℂ) * z i ^ a)
    (fun i => z i ^ s.card.factorial) ?_ w
  intro k hk
  simpa only [pow_add,pow_mul,← mul_assoc] using
    (rational_power_relation s c hN hzN (ha k hk)).mpr h

end EAC.Theorem2A
end
