import IU211Base
import IU211FlipPrefix

/-! Least-Supports.tex 85–96 and 143–148. Averaging private fair flips. -/
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

def maskXor (z x : Ω) : Ω := fun i j => x i j != z i j

lemma maskXor_meas {X : Type*} [MeasurableSpace X] {z x : X → Ω}
    (mz : Measurable z) (mx : Measurable x) :
    Measurable (fun t => maskXor (z t) (x t)) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  exact (measurable_of_finite (fun p : Bool × Bool => p.1 != p.2)).comp
    (((mx.eval (a := i)).eval (a := j)).prodMk ((mz.eval (a := i)).eval (a := j)))

/-- Conditional on the first array, the entire XOR of a fresh array is fair. -/
theorem maskXor_prod : MeasurePreserving
    (fun z : Ω × Ω => (z.1,maskXor z.2 z.1)) (μ.prod μ) (μ.prod μ) := by
  have m := measurable_fst.prodMk (maskXor_meas (X := Ω × Ω) measurable_snd measurable_fst)
  refine ⟨m, ?_⟩
  ext A ma
  rw [Measure.map_apply m ma, Measure.prod_apply (m ma), Measure.prod_apply ma]
  apply lintegral_congr
  intro x
  have mp : MeasurePreserving (maskXor x) μ μ :=
    ⟨maskXor_meas measurable_const measurable_id,xor_law x⟩
  have comm (y : Ω) : maskXor y x = maskXor x y := by
    funext i j
    unfold maskXor
    cases x i j <;> cases y i j <;> rfl
  rw [← mp.measure_preimage (measurable_prodMk_left ma).nullMeasurableSet]
  congr 1
  ext y
  change (x, maskXor y x) ∈ A ↔ (x, maskXor x y) ∈ A
  rw [comm]

variable {S : Set ℕ} {f : Ω → C} {p : ℝ}

theorem mask_collision (mf : Measurable f)
    (h : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) → {i | g i ≠ 0}.Finite →
      p ≤ μ.real {x | f x = f (flip g x)}) (z : Ω) :
    p ≤ μ.real {x | f x = f (mix S x (maskXor z x))} := by
  classical
  let g (n i : ℕ) := if i ∈ S ∨ n ≤ i then 0 else maskPrefix n (z i)
  let v (x : Ω) := mix S x (maskXor z x)
  have mv : MeasurePreserving v μ μ := by
    let w : Ω := fun i j => if i ∈ S then false else z i j
    have e : v = maskXor w := by
      funext x i j
      by_cases hi : i ∈ S <;> simp [v,mix,maskXor,w,hi]
    rw [e]
    exact ⟨maskXor_meas measurable_const measurable_id,xor_law w⟩
  refine flip_prefix_transfer (fun n => flip_mp (g n)) mv ?_ mf ?_
  · intro i j
    filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with n hi hj x
    by_cases hs : i ∈ S <;> simp [g,flip,v,mix,maskXor,hs,hi.not_ge,maskPrefix_bit hj]
  · intro n
    refine h (g n) (fun i hi => by simp [g,hi]) ((Finset.range n).finite_toSet.subset ?_)
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun he => hi (by simp [g,he]))

/-- A bound on every finite private flip extends to a full independent
resampling of the complementary rows. The fixed set need not be finite. -/
theorem flip_private_collision (mf : Measurable f)
    (h : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) → {i | g i ≠ 0}.Finite →
      p ≤ μ.real {x | f x = f (flip g x)}) :
    p ≤ (μ.prod μ).real {z | f z.1 = f (mix S z.1 z.2)} := by
  by_cases hp : 0 ≤ p
  · let A := {z : Ω × Ω | f z.1 = f (mix S z.1 z.2)}
    have mm := mix_meas (X := Ω × Ω) S measurable_fst measurable_snd
    have ma : MeasurableSet A := measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp mm)
    have L : ENNReal.ofReal p ≤ (μ.prod μ) A := by
      rw [← maskXor_prod.measure_preimage ma.nullMeasurableSet,
        Measure.prod_apply_symm (maskXor_prod.measurable ma)]
      calc
        _ = ∫⁻ _ : Ω, ENNReal.ofReal p ∂μ := by simp
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          have e := ENNReal.ofReal_le_ofReal (mask_collision mf h z)
          rw [ofReal_measureReal] at e
          exact e
    simpa only [A,measureReal_def,ENNReal.toReal_ofReal hp] using ENNReal.toReal_mono (measure_ne_top _ _) L
  · exact le_trans (le_of_not_ge hp) measureReal_nonneg

theorem flip_collision {F : Window} (mf : Measurable f) {ε : ℝ}
    (h : ∀ g : ℕ → ℕ, (∀ i ∈ F, g i = 0) →
      1-ε ≤ μ.real {x | f x = f (flip g x)}) :
    1-ε ≤ (μ.prod μ).real {z | f z.1 = f (mix (↑F) z.1 z.2)} :=
  flip_private_collision mf fun g hg _ => h g hg

/-- A section ignoring the assigned coordinates is trivial if its invariant
Boolean read has a sure collision after resampling all private rows. -/
theorem private_zero_one {ι : Type*} (action : ι → Ω → Ω) (ok : ι → Prop)
    {B : Set Ω} (mb : MeasurableSet B) (d : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ g, ok g → ∀ᵐ x ∂μ, x ∈ B ↔ action g x ∈ B)
    (law : ∀ b : Ω → C, Measurable b →
      (∀ g, ok g → 1 ≤ μ.real {x | b x = b (action g x)}) →
      1 ≤ (μ.prod μ).real {z | b z.1 = b (mix S z.1 z.2)}) :
    μ B = 0 ∨ μ Bᶜ = 0 := by
  classical
  let b : Ω → C := fun x => if x ∈ B then fun _ => true else fun _ => false
  have mb' : Measurable b := Measurable.ite mb measurable_const measurable_const
  have bit (x y) : b x = b y ↔ (x ∈ B ↔ y ∈ B) := by
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [b,hx,hy,funext_iff]
  have same (x y) : b x = b (mix S x y) ↔ b x = b y := by
    rw [bit,bit]
    have e : (mix S x y ∈ B) = (y ∈ B) := d fun i hi => by
      simp only [mix,show i ∉ S from hi,ite_false]
    rw [e]
  have L : 1 ≤ (μ.prod μ).real {z | b z.1 = b (mix S z.1 z.2)} := by
    apply law b mb'
    intro g hg
    have e : {x | b x = b (action g x)} =ᵐ[μ] univ := by
      filter_upwards [inv g hg] with x hx
      exact propext ⟨fun _ => mem_univ _,fun _ => (bit _ _).mpr hx⟩
    rw [measureReal_congr e,probReal_univ]
  simp only [same] at L
  have full : ∀ᵐ z ∂μ.prod μ, b z.1 = b z.2 := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (mb'.comp measurable_fst) (mb'.comp measurable_snd))).mpr
    have e := congrArg ENNReal.ofReal (le_antisymm measureReal_le_one L)
    rwa [ofReal_measureReal,ENNReal.ofReal_one] at e
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod full).exists
  by_cases h : x ∈ B
  · exact Or.inr (mem_ae_iff.mp (hx.mono fun y hy => ((bit x y).mp hy).mp h))
  · exact Or.inl (compl_mem_ae_iff.mp (hx.mono fun y hy => mt ((bit x y).mp hy).mpr h))

/-- Once the rows in S have been assigned, their former contents are
irrelevant. Invariance modulo null sets under the countable finite-bit
subgroup suffices on this fixed section. -/
theorem flip_private_zero_one {B : Set Ω} (mb : MeasurableSet B)
    (d : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) → {i | g i ≠ 0}.Finite →
      ∀ᵐ x ∂μ, x ∈ B ↔ flip g x ∈ B) : μ B = 0 ∨ μ Bᶜ = 0 := by
  apply private_zero_one flip (fun g => (∀ i ∈ S, g i = 0) ∧ {i | g i ≠ 0}.Finite) mb d
    (fun g hg => inv g hg.1 hg.2)
  exact fun _ mf h => flip_private_collision mf fun g hg hf => h g ⟨hg,hf⟩

theorem flip_zero_one {B : Set Ω} (mb : MeasurableSet B)
    (d : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) →
      ∀ᵐ x ∂μ, x ∈ B ↔ flip g x ∈ B) : μ B = 0 ∨ μ Bᶜ = 0 :=
  flip_private_zero_one mb d fun g hg _ => inv g hg

end InvariantsUniversality.RowCore
