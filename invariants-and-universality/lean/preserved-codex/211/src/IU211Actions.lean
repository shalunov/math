import IU211Meet
import IU211Small
import IU211Hits
import IU211Category
import IU211CatAtoms
import IU211ProbAtoms

/-! The two actions on literal lists with a typical enumeration. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

lemma prob_theory : Theory (ae μ) := by
  refine ⟨@mix_ae,@ae_mix,?_,prob_atoms⟩
  intro p m
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := μ) m.compl) measurable_const

lemma cat_theory : Theory (residual Ω) := ⟨@mix_res,@res_mix,cat_quant,cat_atoms⟩

lemma res_ne : (residual Ω).NeBot :=
  ⟨fun h => (dense_of_mem_residual (empty_mem_iff_bot.mpr h)).nonempty.ne_empty rfl⟩

def BitChanges (A : Family) :=
  ∀ x y : Ω, (∀ i, {j | x i j ≠ y i j}.Finite) → A x = A y

def ByParts {κ : Type*} (part : ℕ → κ) (A : Family) :=
  ∀ σ : Perm, (∀ i, part (σ i) = part i) → ∀ x, A (act σ x) = A x

variable {κ : Type*} {part : ℕ → κ} {L : Filter Ω} {A : Family} {S : Set ℕ}

lemma BitChanges.inv (a : BitChanges A) (g : ℕ → ℕ) (x : Ω) : A (flip g x) = A x := by
  apply a
  intro i
  apply (finite_Iio (g i)).subset
  intro j hj
  by_contra n
  have le : g i ≤ j := le_of_not_gt n
  exact hj (by simp [flip,Nat.testBit_eq_false_of_lt (le.trans_lt Nat.lt_two_pow_self)])

lemma mix_flip {g : ℕ → ℕ} (h : ∀ i ∈ S, g i = 0) (x y : Ω) :
    mix S x (flip g y) = flip g (mix S x y) := by
  funext i j
  by_cases hi : i ∈ S
  · simp [mix,flip,hi,h i hi]
  · simp [mix,flip,hi]

lemma mix_perm {σ : Perm} (h : ∀ i ∈ S, σ i = i) (x y : Ω) :
    mix S x (act σ y) = act σ (mix S x y) := by
  funext i
  by_cases hi : i ∈ S
  · simp [mix,act,hi,h i hi]
  · have n : σ i ∉ S := fun e => hi (σ.injective (h _ e) ▸ e)
    simp [mix,act,hi,n]

lemma perm_mp (σ : Perm) : MeasurePreserving (act σ) μ μ := ⟨act_meas σ,act_law σ⟩

lemma res_flip (g : ℕ → ℕ) : Tendsto (flip g) (residual Ω) (residual Ω) := by
  have c : Continuous (flip g) := flip_cont.comp (continuous_const.prodMk continuous_id)
  let e : Ω ≃ₜ Ω := ⟨⟨flip g,flip g,flip_invol g,flip_invol g⟩,c,c⟩
  exact tendsto_residual_of_isOpenMap c e.isOpenMap

lemma res_act (σ : Perm) : Tendsto (act σ) (residual Ω) (residual Ω) := by
  have c (τ : Perm) : Continuous (act τ) := continuous_pi fun _ => continuous_apply _
  let e : Ω ≃ₜ Ω := ⟨⟨act σ,act σ.symm,fun x => funext fun i =>
    congrArg x (σ.apply_symm_apply i),fun x => funext fun i =>
    congrArg x (σ.symm_apply_apply i)⟩,c _,c _⟩
  exact tendsto_residual_of_isOpenMap (c σ) e.isOpenMap

def Stable (L : Filter Ω) (A : Family) (S : Set ℕ) (B : Set Ω) :=
  ∀ g : Ω → Ω, (∀ x, A (g x) = A x) →
    (∀ x y, mix S x (g y) = g (mix S x y)) →
    (∀ p : Ω → Prop, (∀ᶠ x in L, p x) → ∀ᶠ x in L, p (g x)) →
    ∀ᶠ x in L, g x ∈ B ↔ x ∈ B

lemma zero_from (t : Theory L) (a : Listed L A)
    (z : ∀ B : Set Ω, MeasurableSet B → DependsOn (fun y => y ∈ B) Sᶜ →
      Stable L A S B → B ∈ L ∨ Bᶜ ∈ L) : Zero L A S := by
  obtain ⟨D,d,e⟩ := a.regular
  filter_upwards [t.push S e] with x hx v hv
  let B := {y | v ∈ D (mix S x y)}
  have m : MeasurableSet B := d.graph.test (mix_meas S measurable_const measurable_id)
    measurable_const
  have dep : DependsOn (fun y => y ∈ B) Sᶜ := by
    intro y y' hy
    have q : mix S x y = mix S x y' := by
      funext i
      by_cases hi : i ∈ S
      · simp [mix,hi]
      · simp [mix,hi,hy i hi]
    simp only [B,mem_ofPred_eq,q]
  have inv : Stable L A S B := by
    intro g h c p
    filter_upwards [hx,p _ hx] with y hy hgy
    change v ∈ D (mix S x (g y)) ↔ v ∈ D (mix S x y)
    rw [hy,hgy,c,h]
  rcases z B m dep inv with b|n
  · filter_upwards [hx,b] with y hy by'
    exact (show D (mix S x y) = A (mix S x y) from hy) ▸ (show v ∈ D (mix S x y) from by')
  · obtain ⟨y,hy,he,hn⟩ := (hv.and_eventually (hx.and n)).exists
    exact (hn (show v ∈ D (mix S x y) by rwa [he])).elim

lemma prob_zero_alt {B : Set Ω} (h : μ B = 0 ∨ μ Bᶜ = 0) :
    B ∈ ae μ ∨ Bᶜ ∈ ae μ := by
  rw [mem_ae_iff,mem_ae_iff,compl_compl]
  exact h.symm

theorem prob_bit_zero (a : Listed (ae μ) A) (i : BitChanges A) (S : Set ℕ) :
    Zero (ae μ) A S := by
  refine zero_from prob_theory a fun B m d s => prob_zero_alt (flip_zero_one m d ?_)
  intro g h
  exact (s _ (i.inv g) (mix_flip h) (fun _ => (flip_mp g).quasiMeasurePreserving.ae)).mono
    fun _ e => e.symm

theorem cat_bit_zero (a : Listed (residual Ω) A) (i : BitChanges A) (S : Set ℕ) :
    Zero (residual Ω) A S := by
  refine zero_from cat_theory a fun B m d s => cat_flip_zero m d ?_
  exact fun g h => s _ (i.inv g) (mix_flip h) (fun _ => (res_flip g).eventually)

theorem prob_part_zero (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : Listed (ae μ) A) (i : ByParts part A) (fin : S.Finite) :
    Zero (ae μ) A S := by
  rw [← fin.coe_toFinset]
  refine zero_from prob_theory a fun B m d s => prob_zero_alt (perm_zero_one inf m d ?_)
  intro σ w h
  exact (s _ (i σ w) (mix_perm (S := ↑fin.toFinset) h)
    (fun _ => (perm_mp σ).quasiMeasurePreserving.ae)).mono fun _ e => e.symm

theorem cat_part_zero (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : Listed (residual Ω) A) (i : ByParts part A) (fin : S.Finite) :
    Zero (residual Ω) A S := by
  refine zero_from cat_theory a fun B m d s => cat_perm_zero inf fin m d ?_
  exact fun σ w h => s _ (i σ w) (mix_perm h) (fun _ => (res_act σ).eventually)

end InvariantsUniversality.RowCore
