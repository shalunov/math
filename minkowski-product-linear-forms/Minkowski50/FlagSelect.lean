module

public import Minkowski50.FlagPrep

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false
variable {d k : ℕ}

lemma ub (s : Finset ι) (f : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, f i ≤ C := by
  obtain ⟨B,hB⟩ := (s.image f).finite_toSet.bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun i hi =>
    (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi))).trans (le_max_right _ _)⟩

lemma pos_uniform (P : Finset E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset E, S ⊆ P → Positive S →
      ∃ w : E, ‖w‖ ≤ K ∧ ∀ p ∈ S, (1:ℝ) ≤ ⟪w,p⟫ := by
  have hw : ∀ S : Finset E, Positive S → ∃ w : E, ∀ p ∈ S, (1:ℝ) ≤ ⟪w,p⟫ := fun _ h => h
  choose! w hw using hw
  obtain ⟨K,hK,hK'⟩ := ub P.powerset (fun S => ‖w S‖)
  exact ⟨K,hK,fun S hs hp => ⟨w S,hK' _ (mem_powerset.mpr hs),hw S hp⟩⟩

lemma threshold (P Q : Finset E) (C : ℝ) (hc : 0 ≤ C) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ S : Finset E, S ⊆ P → Positive S → ∀ q ∈ Q,
      ∀ x : E, T ≤ ⟪x,q⟫ → (∀ p ∈ S, -C ≤ ⟪x,p⟫) → Positive (insert q S) := by
  obtain ⟨K,hK,hW⟩ := pos_uniform P
  obtain ⟨D,hD,hQ⟩ := ub Q (fun p => ‖p‖)
  refine ⟨1+(C+1)*(K*D), by positivity, fun S hs hu q hq x hx hxs => ?_⟩
  obtain ⟨w,hk,hw⟩ := hW S hs hu
  refine ⟨(C+1) • w + x, fun p hp => ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  rcases Finset.mem_insert.mp hp with rfl | hp
  · have hh := (abs_real_inner_le_norm w p).trans
      (mul_le_mul hk (hQ p hq) (norm_nonneg p) hK)
    linarith only [hx,mul_le_mul_of_nonneg_left (abs_le.mp hh).1
      (show 0 ≤ C+1 by linarith)]
  · linarith only [hxs p hp,mul_le_mul_of_nonneg_left (hw p hp)
      (show 0 ≤ C+1 by linarith)]

def active (A : Blocker ι E d) (s : Finset ι) (x : E) := ∀ i ∈ s, x ∈ A.cut i

lemma next_level (A : Blocker ι E d) (P : Finset E) (C : ℝ) (hc : 0 ≤ C) (k : ℕ) :
    ∃ (q : Finset ι → E) (P' : Finset E) (C' : ℝ), P ⊆ P' ∧ C ≤ C' ∧
      ∀ s : Finset ι, s.card = k+1 → ∀ x, active A s x →
        q s ∈ P' ∧ -C' ≤ ⟪x,q s⟫ ∧
        ∀ S : Finset E, S ⊆ P → S.card ≤ k → Positive S →
          (∀ p ∈ S, -C ≤ ⟪x,p⟫) → Positive (insert (q s) S) := by
  obtain ⟨T,hT,hth⟩ := threshold P A.pool C hc
  obtain ⟨U,hU⟩ := A.near T
  let F := P.powerset.filter (fun S => S.card ≤ k)
  have pick : ∀ s : Finset ι, s.card = k+1 → (∃ x, active A s x) →
      ∃ (q : E) (B : ℝ), (s ⊆ U ∨ (q ∈ A.pool ∧ B = 0)) ∧
        ∀ x, active A s x → -B ≤ ⟪x,q⟫ ∧
          ∀ S : Finset E, S ⊆ P → S.card ≤ k → Positive S →
            (∀ p ∈ S, -C ≤ ⟪x,p⟫) → Positive (insert q S) := by
    intro s hs hact
    by_cases hu : s ⊆ U
    · obtain ⟨q,⟨B,hq⟩,havoid⟩ := tight_avoid {x|active A s x} F
        (fun S hS => A.rank s hact S
          ((mem_filter.mp hS).2.trans_lt (by omega)))
      exact ⟨q,B,.inl hu,fun x hx => ⟨hq x hx,fun S hp hk hpos _ =>
        positive_extend hpos (havoid S (mem_filter.mpr ⟨mem_powerset.mpr hp,hk⟩))⟩⟩
    · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hu
      obtain ⟨q,hq,hq'⟩ := hU i hn
      refine ⟨q,0,.inr ⟨hq,rfl⟩,fun x hx => ?_⟩
      have ht := hq' x (hx i hi)
      exact ⟨by simpa using hT.trans ht, fun S hp _ hs => hth S hp hs q hq x ht⟩
  choose! q B h using pick
  obtain ⟨D,hD,hb⟩ := ub U.powerset B
  refine ⟨q,P ∪ (A.pool ∪ U.powerset.image q),max C D,
    Finset.subset_union_left, le_max_left _ _,fun s hs x hx => ?_⟩
  obtain ⟨ha,hw⟩ := h s hs ⟨x,hx⟩
  obtain ⟨hc',hw'⟩ := hw x hx
  refine ⟨Finset.mem_union_right _ ?_, le_trans (neg_le_neg ?_) hc',hw'⟩
  · rcases ha with hu|hu
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (mem_powerset.mpr hu))
    · exact Finset.mem_union_left _ hu.1
  · apply le_trans _ (le_max_right _ _)
    rcases ha with hu|hu
    · exact hb s (mem_powerset.mpr hu)
    · exact hu.2.le.trans hD

end Inhomogeneous.Flags
end
