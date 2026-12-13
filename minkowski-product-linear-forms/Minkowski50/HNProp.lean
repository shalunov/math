module

public import Minkowski50.HNSplit

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real Inhomogeneous.Cert
variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

lemma join_profile (h : Link A B C W) (ha : A.det ≠ 0) (hs : 0 < s)
    {a u : ℝ} (hu : 1 ≤ u) (hle : a ≤ u) (he : B.det^2 = u^r)
    (hb : 12*M B ≤ r*u) (hc : ProfileBound C u) :
    ProfileBound A a := by
  obtain ⟨hc₀,k,D,t,hk,hk',ht,ht',hd,hsD,hm,heq⟩ := hc
  have ht₁ := hu.trans ht
  have hh : (r:ℝ)+s=n := by exact_mod_cast h.card
  have hA : A.det^2 = u^r*C.det^2 := h.det.trans (by rw [he])
  have h₁ : 1 ≤ u^r := one_le_pow₀ hu
  have h₂ : 1 ≤ C.det^2 := (one_le_pow₀ ht₁).trans hd
  have h₃ := h.bound ha
  refine ⟨?_,k,D,t,hk,(by have := h.card;omega),hle.trans ht,?_,?_,hsD,?_,?_⟩
  · rw [hA]
    linarith [lever' (r:=r) hu, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · rw [hA, ←h.card,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hu) ht _) ht' (sq_nonneg _)
      (zero_le_one.trans (one_le_pow₀ ht₁))
  · rw [hA]
    exact hd.trans (le_mul_of_one_le_left (sq_nonneg _) h₁)
  · exact (mul_le_mul_of_nonneg_left (h.dual_min_le ha hs) (zero_le_one.trans ht₁)).trans hm
  · rw [hA,Real.log_mul (zero_lt_one.trans_le h₁).ne' (zero_lt_one.trans_le h₂).ne']
    linarith [lever (r:=r) hu ht]

theorem profile (hn : 0 < n) (ha : A.det ≠ 0) {a : ℝ} (hh : 1 ≤ a)
    (hl : Above A a) (hb : AllBasic n) : ProfileBound A a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    obtain ⟨p,u,hp,hu,he,hfull⟩ := slope_min ha hn hh hl
    have hu₀ := hh.trans hu
    rcases p.le.eq_or_lt with hk|hk
    · have hA : A.det^2 = u^n := by
        have hh' := hfull (whole n)
        rw [gram_whole] at hh'
        rw [hk] at he
        exact le_antisymm ((min_full ha p hk).trans he.le) hh'
      exact profile_single ha hn hu₀ hu hfull hA hb
    · obtain ⟨B,C,W,h,_,hv⟩ := split_pack ha p.z p.full hk (Nat.add_sub_of_le hk.le)
      have hb' : B.det^2 = u^p.k := le_antisymm (hv.trans he.le) (block_min hfull h ha)
      have hs : 0 < n-p.k := by omega
      have hs' : n-p.k < n := by omega
      have hA : AllBasic p.k := fun i hi hi' => hb i hi (hi'.trans hk.le)
      have hC : AllBasic (n-p.k) := fun i hi hi' => hb i hi (hi'.trans hs'.le)
      refine join_profile h ha hs hu₀ hu hb' ?_ ?_
      · exact normal_bound (h.invert ha).1 hp hu₀ (h.above_B ha hfull) hb' hA
      · exact ih _ hs' hs (h.invert ha).2 hu₀ (h.above_C ha hu₀ hfull hb') hC

end Inhomogeneous.Frame
end
