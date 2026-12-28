/-
Obtain *simultaneous* stability of the whole rounded tail on a set of
measure >63/64. First truncate the pointwise error by a single K, then
use disjoint boundary strips and summability. No integrability of the
pointwise bound is assumed.
-/
import IU42Probability
import IU42Bands

open Set Filter MeasureTheory IUA42.IntervalGame
set_option autoImplicit false
noncomputable section
namespace IUA42.Round

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem width_pos (n : ℕ) : 0 < width n := Nat.pow_pos (Nat.succ_pos _)

def bad (W K i : ℕ) (f : Ω → ℕ) := {x | Band W K i (f x)}

theorem choose_band {f : Ω → ℕ} (hf : Measurable f) (K W : ℕ) (hw : 0 < W) :
    ∃ i, (stride K ≤ W → i < W / stride K) ∧
      μ.real (bad W K i f) ≤ 2*(stride K : ℝ) / W := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  by_cases hk : stride K ≤ W
  · have hp := Nat.div_pos hk (stride_pos K)
    obtain ⟨i,hi,hm⟩ := Prob.finite_average (A := fun i => bad W K i f)
      hp (fun i => mArg hf (Band W K i)) (fun _ _ _ h h' => band_unique h h') μ
    refine ⟨i,fun _ => hi,le_trans hm ?_⟩
    have hp' : (0:ℝ) < (W / stride K : ℕ) := by exact_mod_cast hp
    rw [div_le_div_iff₀ hp' hw',one_mul]
    exact_mod_cast slots_lower (stride_pos K) hk
  · refine ⟨0,fun h => False.elim (hk h),le_trans (Prob.atMostOne _ _) ?_⟩
    rw [le_div_iff₀ hw',one_mul]
    exact_mod_cast (show W ≤ 2*stride K by omega)

theorem summable_width (K : ℕ) : Summable fun m => 2*(stride K : ℝ) / (width m : ℝ) := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ) / (n : ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [width,Nat.cast_pow,mul_one_div] using hs.mul_left (2*(stride K : ℝ))

def controlled (g : Ω → SeqNat) (σ : Fin 64 → Ω → Ω) (K : ℕ) : Set Ω :=
  {x | ∀ s m, Near K (g x m) (g (σ s x) m)}

theorem controls_meas {g : Ω → SeqNat} {σ : Fin 64 → Ω → Ω}
    (hg : Measurable g) (hσ : ∀ s, Measurable (σ s)) (K : ℕ) :
    MeasurableSet (controlled g σ K) :=
  mAll fun s => mAll fun m => mArg
    (((measurable_pi_apply m).comp hg).prodMk ((measurable_pi_apply m).comp (hg.comp (hσ s))))
      fun z => Near K z.1 z.2

theorem truncate {g : Ω → SeqNat} {σ : Fin 64 → Ω → Ω}
    (hd : ∀ x s, ∃ K, ∀ m, Near K (g x m) (g (σ s x) m)) :
    ∃ K, 63/64 < μ.real (controlled g σ K) := by
  have hm : Monotone (controlled g σ) :=
    fun _ _ h _ hx s m => (hx s m).mono h
  have he : (⋃ K, controlled g σ K) = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro x
    choose K hK using hd x
    exact ⟨Finset.univ.sup K,fun s m => (hK s m).mono (Finset.le_sup (Finset.mem_univ s))⟩
  apply Prob.large_stage hm
  rw [he,probReal_univ]
  norm_num

theorem stable_tail {g : Ω → SeqNat} {σ : Fin 64 → Ω → Ω}
    (hg : Measurable g) (hσ : ∀ s, Measurable (σ s))
    (hd : ∀ x s, ∃ K, ∀ m, Near K (g x m) (g (σ s x) m)) :
    ∃ Q : Ω → SeqNat, Measurable Q ∧
      (∀ x, Late fun m => Near (width m) (g x m) (Q x m * width m)) ∧
      ∃ R : Set Ω, MeasurableSet R ∧ 63/64 < μ.real R ∧ ∀ x ∈ R, ∀ i, Q (σ i x) = Q x := by
  obtain ⟨K,hK⟩ := truncate μ hd
  choose i hi hb using fun m =>
    choose_band μ ((measurable_pi_apply m).comp hg) K (width m) (width_pos m)
  let B := fun m => bad (width m) K (i m) (fun x => g x m)
  have hb' : Summable fun m => μ.real (B m) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hb (summable_width K)
  have hm (m) : MeasurableSet (B m) :=
    mArg ((measurable_pi_apply m).comp hg) (Band (width m) K (i m))
  let G := controlled g σ K
  let E := fun N => {x | x ∈ G ∧ ∀ m ≥ N, x ∉ B m}
  have hmono : Monotone E :=
    fun _ _ h _ hx => ⟨hx.1,fun _ hm' => hx.2 _ (le_trans h hm')⟩
  have hreal : μ.real (⋃ N, E N) = μ.real G := by
    apply measureReal_congr
    apply eventuallyEqSet_iff.mpr
    filter_upwards [Prob.avoid hb'] with x hx
    obtain ⟨N,hN⟩ := hx
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,hz⟩ => hz.1,fun hx' => ⟨N,hx',hN⟩⟩
  obtain ⟨N,hN⟩ := Prob.large_stage hmono (show 63/64 < μ.real (⋃ N, E N) by rw [hreal]; exact hK)
  let b := max N (stride K)
  let Q : Ω → SeqNat := fun x m => if b ≤ m then bucket (width m) K (i m) (g x m) else 0
  have hQ : Measurable Q := by
    refine Measurable.of_eval fun m => ?_
    by_cases h : b ≤ m
    · simp only [Q,ite_eq_left h]
      exact (measurable_of_countable (bucket _ _ _)).comp ((measurable_pi_apply m).comp hg)
    · simp only [Q,ite_eq_right h]
      exact measurable_const
  have hmE : MeasurableSet (E N) := mAnd (controls_meas hg hσ K)
    (mAll fun m => (mConst (N ≤ m)).imp (hm m).compl)
  refine ⟨Q,hQ,?_,E N,hmE,hN,?_⟩
  · intro x
    refine ⟨b,fun m hm' => ?_⟩
    simp only [Q,ite_eq_left hm']
    exact bucket_near _ _ _ _ (width_pos m)
  · intro x hx s
    funext m
    by_cases h : b ≤ m
    · have hn : N ≤ m := le_trans (le_max_left _ _) h
      have hk : stride K ≤ m := le_trans (le_max_right _ _) h
      simp only [Q,ite_eq_left h]
      exact (bucket_same (width_pos m) (hi m (width_large hk)) (hx.2 m hn) (hx.1 s m)).symm
    · simp only [Q,ite_eq_right h]

end IUA42.Round
