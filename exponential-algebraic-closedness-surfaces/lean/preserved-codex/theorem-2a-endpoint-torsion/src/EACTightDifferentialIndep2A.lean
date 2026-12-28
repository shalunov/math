module
public import EACTightShiftTest2A

/-!
# Theorem 2A. Minimal-support logarithmic independence

Differentiate a shortest linear relation and cancel one term.
Its coefficient ratios then realize all the logarithmic derivative
differences. This argument only requires the lifted derivations and
the field of mixed coefficients.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ : Type} {n : ℕ} {a : Vec n} {U : Ultrafilter ι}

theorem shortest_linear_relation {F K : Type} [Field F] [Field K] [Algebra F K]
    {y : κ → K} (hy : ∀ i, y i ≠ 0) (hn : ¬ LinearIndependent F y) :
    ∃ (s : Finset κ) (c : κ → F), (∑ i ∈ s, c i • y i) = 0 ∧
      (∀ i ∈ s, c i ≠ 0) ∧ (∃ i ∈ s, ∃ j ∈ s, i ≠ j) ∧
      (∀ d : κ → F, (∑ i ∈ s, d i • y i) = 0 →
        ∀ i ∈ s, d i = 0 → ∀ j ∈ s, d j = 0) := by
  classical
  let P (r : ℕ) := ∃ (s : Finset κ) (c : κ → F), (∑ i ∈ s, c i • y i) = 0 ∧
      (∃ i ∈ s, c i ≠ 0) ∧ r = s.card
  have hP : ∃ r, P r := by
    obtain ⟨s,c,hs,hi⟩ := not_linearIndependent_iff.mp hn
    exact ⟨_,s,c,hs,hi,rfl⟩
  obtain ⟨s,c,hs,⟨i,hi,hc⟩,hsize⟩ := Nat.find_spec hP
  have hmin (d : κ → F) (hd : (∑ k ∈ s, d k • y k) = 0)
      (u : κ) (hu : u ∈ s) (hz : d u = 0) (v : κ) (hv : v ∈ s) : d v = 0 := by
    by_contra hdn
    have hvu : v ≠ u := by rintro rfl; contradiction
    have he : (∑ k ∈ s.erase u, d k • y k) = 0 := by
      have eq := Finset.sum_erase_add s (fun k => d k • y k) hu
      simpa only [hz,zero_smul,add_zero] using eq.trans hd
    have hle := Nat.find_min' hP (m := (s.erase u).card)
      ⟨_,d,he,⟨v,Finset.mem_erase.mpr ⟨hvu,hv⟩,hdn⟩,rfl⟩
    rw [hsize] at hle
    exact (Finset.card_lt_card (Finset.erase_ssubset hu)).not_ge hle
  refine ⟨s,c,hs,(fun j hj h => hc (hmin c hs j hj h i hi)),⟨i,hi,?_⟩,hmin⟩
  by_contra he
  push Not at he
  have hv := Finset.sum_eq_single_of_mem i hi
    (f := fun j => c j • y j) (fun j hj hji => (hji (he j hj).symm).elim)
  exact (smul_ne_zero hc (hy i)) (hv.symm.trans hs)

theorem differential_linear_independence {y : κ → Ultra U} (hy : ∀ i, y i ≠ 0)
    (hm : ∀ i (D : Derivation ℚ ℂ ℂ), ld D (y i) ∈ mixedField U)
    (hne : ∀ i j, i ≠ j → ∀ z : Ultra U, z ≠ 0 → z ∈ mixedField U →
      (∀ D : Derivation ℚ ℂ ℂ, ld D (y i / y j) = ld D z) → False) :
    LinearIndependent (mixedField U) y := by
  classical
  by_contra hn
  obtain ⟨s,c,hs,hc,⟨i,hi,j,hj,hij⟩,hmin⟩ := shortest_linear_relation hy hn
  let b (k : κ) := (c k : Ultra U)
  have hb (k : κ) (hk : k ∈ s) : b k ≠ 0 := fun h => hc k hk (Subtype.ext h)
  have he : (∑ k ∈ s, b k * y k) = 0 := hs
  refine hne i j hij (b j / b i) (div_ne_zero (hb j hj) (hb i hi))
    (div_mem (c j).property (c i).property) ?_
  intro D
  let f (k : κ) := ld D (b k) + ld D (y k)
  have hf (k : κ) : f k ∈ mixedField U :=
    add_mem (div_mem (liftDeriv_mixed D (c k).property) (c k).property) (hm k D)
  let d (k : κ) : mixedField U := ⟨(f k - f i) * b k,
    mul_mem (sub_mem (hf k) (hf i)) (c k).property⟩
  have hd : (∑ k ∈ s, d k • y k) = 0 := by
    calc
      _ = ∑ k ∈ s, (liftDeriv U D (b k * y k) - f i * (b k * y k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        change (f k - f i) * b k * y k = _
        have hk0 := mul_ne_zero (hb k hk) (hy k)
        have hfk : f k = ld D (b k * y k) := (dlog_mul _ (hb k hk) (hy k)).symm
        rw [hfk,mul_assoc,sub_mul]
        unfold ld
        rw [div_mul_cancel₀ _ hk0]
      _ = 0 := by rw [Finset.sum_sub_distrib,← map_sum,← Finset.mul_sum,he,
        map_zero,mul_zero,sub_zero]
  have hz : d i = 0 := Subtype.ext (show (f i - f i) * b i = 0 by rw [sub_self,zero_mul])
  have hjz : (f j - f i) * b j = 0 := congrArg Subtype.val (hmin d hd i hi hz j hj)
  have heq : ld D (b j) + ld D (y j) = ld D (b i) + ld D (y i) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hjz).resolve_right (hb j hj))
  unfold ld at *
  rw [dlog_div _ (hy i) (hy j),dlog_div _ (hb j hj) (hb i hi)]
  linear_combination -heq

theorem sampled_ld_mixed {f : ι → ℂ} (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a)
    (D : Derivation ℚ ℂ ℂ) : ld D (sampleExp U f) ∈ mixedField U := by
  obtain ⟨q,hq⟩ := sample_log_span hf
  unfold ld
  rw [hq]
  exact Subalgebra.sum_mem (mixedField U).toSubalgebra fun i _ =>
    (mixedField U).toSubalgebra.smul_mem
      ((mixedField U).div_mem (liftDeriv_mixed D (mixed_constant _)) (mixed_constant _)) _

theorem sampled_exp_linear_independent {f : κ → ι → ℂ}
    (hf : ∀ k, ∀ᶠ i in (U : Filter ι), f k i ∈ Gamma a)
    (hd : ∀ i j, i ≠ j → ¬ InShift a (sampleExp U (f i - f j))) :
    LinearIndependent (mixedField U) (fun k => sampleExp U (f k)) := by
  refine differential_linear_independence (fun k => sampleExp_ne_zero _ _)
    (fun k => sampled_ld_mixed (hf k)) ?_
  intro i j hij z hz hm he
  have ht : ∀ᶠ l in (U : Filter ι), (f i - f j) l ∈ Gamma a :=
    ((hf i).and (hf j)).mono fun _ h => (Gamma a).sub_mem h.1 h.2
  exact hd i j hij (inShift_sampleExp_of_equal_dlog ht hz (ControlsD.mixed hm)
    fun D => by rw [sampleExp_sub]; exact he D)

end EAC.Theorem2A
end
