import Energy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Finsupp.Basic

/-! The finite-support guest of §17.9. A single packing ranges over all
blocks. The allowed pieces are determined by the unmarked tuples.
The real and prime-field versions use the same construction, with the
ordinary and discrete coefficient norms, respectively. -/

namespace IU179
noncomputable section
open InvariantsUniversality.Omission
open scoped Classical

variable {ι R : Type*} [AddCommGroup R]

namespace Packing

private theorem sum_rpow_le {q : ℝ} (hq : 1 ≤ q) (s : Finset ι)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, (g i) ^ q ≤ (∑ i ∈ s, g i) ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans
      (Real.add_rpow_le_rpow_add (hg a) (Finset.sum_nonneg fun i _ => hg i) hq)

private theorem sum_packing_le {D : Finset ι → Prop} {s : Finset (Finset ι)}
    (hs : Admissible D s) (v : Finset ι) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hz : ∀ i, i ∉ v → g i = 0) :
    ∑ t ∈ s, ∑ i ∈ t, g i ≤ ∑ i ∈ v, g i := by
  have h := Finset.sum_biUnion (f := g) hs.2
  simp only [id_eq] at h
  rw [← h]
  calc
    _ = ∑ i ∈ s.biUnion id ∩ v, g i := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      exact fun i hi hni => hz i (fun hiv => hni (Finset.mem_inter.mpr ⟨hi, hiv⟩))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun i _ _ => hg i)

variable (D : Finset ι → Prop) (m : AddGroupNorm R) (w : ι → ℝ) (p : ℝ)

/-- Coordinates including the weight of their block. -/
def coord (x : ι →₀ R) (i : ι) : ℝ := w i * m (x i)

def squares (x : ι →₀ R) (i : ι) : ℝ := (coord m w x i) ^ 2

def values (x : ι →₀ R) : Set ℝ :=
  {r | ∃ s, Admissible D s ∧ energy p s (squares m w x) = r}

theorem zero_mem (x : ι →₀ R) : 0 ∈ values D m w p x :=
  ⟨∅, by simp [Admissible], by simp [energy]⟩

theorem bdd (hp : 2 < p) (x : ι →₀ R) : BddAbove (values D m w p x) := by
  refine ⟨(∑ i ∈ x.support, squares m w x i) ^ (p / 2), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hsq : ∀ i, 0 ≤ squares m w x i := fun i => sq_nonneg _
  refine (sum_rpow_le (show 1 ≤ p / 2 by linarith) s
    (fun t => ∑ i ∈ t, squares m w x i) (fun _ => Finset.sum_nonneg fun i _ => hsq i)).trans ?_
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => hsq i)
    _ (by linarith)
  apply sum_packing_le hs x.support _ hsq
  intro i hi
  simp [squares, coord, Finsupp.notMem_support_iff.mp hi]

/-- The norm before packaging as a normed group. -/
def length (x : ι →₀ R) : ℝ := (sSup (values D m w p x)) ^ (1 / p)

theorem sup_nonneg (hp : 2 < p) (x : ι →₀ R) : 0 ≤ sSup (values D m w p x) :=
  le_csSup (bdd D m w p hp x) (zero_mem D m w p x)

theorem length_nonneg (hp : 2 < p) (x : ι →₀ R) : 0 ≤ length D m w p x :=
  Real.rpow_nonneg (sup_nonneg D m w p hp x) _

theorem length_pow (hp : 2 < p) (x : ι →₀ R) :
    length D m w p x ^ p = sSup (values D m w p x) := by
  rw [length, one_div, Real.rpow_inv_rpow (sup_nonneg D m w p hp x) (by linarith : p ≠ 0)]

theorem energy_le (hp : 2 < p) (x : ι →₀ R) {s : Finset (Finset ι)} (hs : Admissible D s) :
    energy p s (squares m w x) ≤ length D m w p x ^ p := by
  rw [length_pow D m w p hp]
  exact le_csSup (bdd D m w p hp x) ⟨s, hs, rfl⟩

theorem length_pow_le (hp : 2 < p) (x : ι →₀ R) {H : ℝ}
    (h : ∀ s, Admissible D s → energy p s (squares m w x) ≤ H) :
    length D m w p x ^ p ≤ H := by
  rw [length_pow D m w p hp]
  apply csSup_le ⟨0, zero_mem D m w p x⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private theorem energy_nonneg (x : ι →₀ R) (s : Finset (Finset ι)) :
    0 ≤ energy p s (squares m w x) :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

private theorem le_length (hp : 2 < p) (x : ι →₀ R) {s : Finset (Finset ι)}
    (hs : Admissible D s) :
    energy p s (squares m w x) ^ (1 / p) ≤ length D m w p x := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (energy_nonneg m w p x s)
    (length_nonneg D m w p hp x) (by linarith : 0 < p)]
  exact energy_le D m w p hp x hs

private theorem length_le (hp : 2 < p) (x : ι →₀ R) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ s, Admissible D s → energy p s (squares m w x) ^ (1 / p) ≤ H) :
    length D m w p x ≤ H := by
  rw [← Real.rpow_le_rpow_iff (length_nonneg D m w p hp x) hH (by linarith : 0 < p)]
  apply length_pow_le D m w p hp
  intro s hs
  have h' := h s hs
  rwa [one_div, Real.rpow_inv_le_iff_of_pos (energy_nonneg m w p x s)
    hH (by linarith : 0 < p)] at h'

private theorem mixed_minkowski {q : ℝ} (hq : 1 ≤ q) (s : Finset ι)
    (f g h : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 ≤ h i) (hadd : ∀ i, h i ≤ f i + g i) :
    (∑ i ∈ s, (h i) ^ q) ^ (1/q) ≤
      (∑ i ∈ s, (f i) ^ q) ^ (1/q) + (∑ i ∈ s, (g i) ^ q) ^ (1/q) := by
  have hq' : 0 < q := by linarith
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg s hq (fun i _ => hf i) (fun i _ => hg i))
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hh i) _)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hh i) (hadd i) hq'.le)
    (by positivity)

private def euclid (x : ι →₀ R) (t : Finset ι) :=
  (∑ i ∈ t, squares m w x i) ^ (1 / 2 : ℝ)

private theorem euclid_nonneg (x : ι →₀ R) (t : Finset ι) :
    0 ≤ euclid m w x t :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

private theorem euclid_add (hw : ∀ i, 0 < w i) (x y : ι →₀ R) (t : Finset ι) :
    euclid m w (x+y) t ≤ euclid m w x t + euclid m w y t := by
  have hc : ∀ z i, 0 ≤ coord m w z i :=
    fun z i => mul_nonneg (hw i).le (apply_nonneg m _)
  have ha : ∀ i, coord m w (x+y) i ≤ coord m w x i + coord m w y i := by
    intro i
    simp only [coord, Finsupp.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (map_add_le_add m _ _) (hw i).le
  simpa only [Real.rpow_two, euclid, squares] using mixed_minkowski (show (1:ℝ) ≤ 2 by norm_num)
    t _ _ _ (hc x) (hc y) (hc (x+y)) ha

private theorem euclid_sum (x : ι →₀ R) (s : Finset (Finset ι)) :
    ∑ t ∈ s, euclid m w x t ^ p = energy p s (squares m w x) := by
  apply Finset.sum_congr rfl
  intro t _
  unfold euclid squares
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    show (1/2 : ℝ) * p = p/2 by ring]

private theorem length_add (hw : ∀ i, 0 < w i) (hp : 2 < p) (x y : ι →₀ R) :
    length D m w p (x + y) ≤ length D m w p x + length D m w p y := by
  apply length_le D m w p hp _ (add_nonneg (length_nonneg D m w p hp x)
    (length_nonneg D m w p hp y))
  intro s hs
  have h := mixed_minkowski (show 1 ≤ p by linarith) s _ _ _
    (euclid_nonneg m w x) (euclid_nonneg m w y) (euclid_nonneg m w (x+y))
    (euclid_add m w hw x y)
  rw [euclid_sum, euclid_sum, euclid_sum] at h
  exact h.trans (add_le_add (le_length D m w p hp x hs) (le_length D m w p hp y hs))

private theorem length_zero (hp : 2 < p) : length D m w p 0 = 0 := by
  apply le_antisymm _ (length_nonneg D m w p hp _)
  apply length_le D m w p hp _ le_rfl
  intro s _
  have hp' : 0 < p := by linarith
  simp [energy, squares, coord, Real.zero_rpow (by positivity : p/2 ≠ 0),
    Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]

private theorem length_neg (x : ι →₀ R) : length D m w p (-x) = length D m w p x := by
  have he : squares m w (-x) = squares m w x := by
    funext i
    simp only [squares, coord, Finsupp.neg_apply, map_neg_eq_map]
  simp only [length, values, he]

private theorem adm_singleton (s : Finset ι) (hs : D s) : Admissible D {s} := by
  simp [Admissible, hs]

private theorem eq_zero (hsing : ∀ i, D {i}) (hw : ∀ i, 0 < w i) (hp : 2 < p)
    (x : ι →₀ R) (hx : length D m w p x = 0) : x = 0 := by
  ext i
  rw [Finsupp.zero_apply]
  by_contra hi
  have h := energy_le D m w p hp x (adm_singleton D _ (hsing i))
  rw [hx, Real.zero_rpow (by linarith : p ≠ 0)] at h
  simp only [energy, Finset.sum_singleton, squares, coord] at h
  have hm := map_pos_of_ne_zero m hi
  have hwi := hw i
  exact (not_lt_of_ge h) (by positivity)

/-- Packing norm, for arbitrary nondegenerate coefficient norm. -/
def groupNorm (hsing : ∀ i, D {i}) (hw : ∀ i, 0 < w i) (hp : 2 < p) :
    AddGroupNorm (ι →₀ R) where
  toFun := length D m w p
  map_zero' := length_zero D m w p hp
  add_le' := length_add D m w p hw hp
  neg' := length_neg D m w p
  eq_zero_of_map_eq_zero' := eq_zero D m w p hsing hw hp

theorem real_squares (x : ι →₀ ℝ) :
    squares (normAddGroupNorm ℝ) w x = (fun i => (w i * x i) ^ 2) := by
  funext i
  change (w i * ‖x i‖) ^ 2 = _
  rw [mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow]

private theorem energy_smul (a : ℝ) (x : ι →₀ ℝ) (s : Finset (Finset ι)) :
    energy p s (squares (normAddGroupNorm ℝ) w (a • x)) =
      ‖a‖ ^ p * energy p s (squares (normAddGroupNorm ℝ) w x) := by
  have he : ∀ i, squares (normAddGroupNorm ℝ) w (a • x) i =
      ‖a‖ ^ 2 * squares (normAddGroupNorm ℝ) w x i := by
    intro i
    simp only [real_squares, real_squares, Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  simp only [energy, he, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Real.mul_rpow (sq_nonneg _) (show 0 ≤ ∑ i ∈ t, squares (normAddGroupNorm ℝ) w x i from
    Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show 2 * (p / 2) = p by ring]

theorem length_smul_le (hp : 2 < p) (a : ℝ) (x : ι →₀ ℝ) :
    length D (normAddGroupNorm ℝ) w p (a • x) ≤ ‖a‖ * length D (normAddGroupNorm ℝ) w p x := by
  have hx := length_nonneg D (normAddGroupNorm ℝ) w p hp x
  rw [← Real.rpow_le_rpow_iff (length_nonneg D _ w p hp _) (mul_nonneg (norm_nonneg a) hx)
    (by linarith : 0 < p), Real.mul_rpow (norm_nonneg a) hx]
  apply length_pow_le D _ w p hp
  intro s hs
  rw [energy_smul]
  exact mul_le_mul_of_nonneg_left (energy_le D _ w p hp x hs) (by positivity)

end Packing

variable (D : Finset ι → Prop) (hsing : ∀ i, D {i}) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
  (p : ℝ) (hp : 2 < p) (q : ℕ)

/-- The real block norm on finite supports. -/
abbrev realNorm (D : Finset ι → Prop) (hsing : ∀ i, D {i}) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (p : ℝ) (hp : 2 < p) : NormedAddCommGroup (ι →₀ ℝ) :=
  (Packing.groupNorm D (normAddGroupNorm ℝ) w p hsing hw hp).toNormedAddCommGroup

/-- Scalar multiplication is compatible with the real block norm. -/
abbrev realSpace (D : Finset ι → Prop) (hsing : ∀ i, D {i}) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (p : ℝ) (hp : 2 < p) :
    letI := realNorm D hsing w hw p hp
    NormedSpace ℝ (ι →₀ ℝ) := by
  letI := realNorm D hsing w hw p hp
  exact { toModule := Finsupp.module ι ℝ
          norm_smul_le := Packing.length_smul_le D w p hp }

/-- Over a prime field we may fix the real exponent to 4. -/
abbrev primeNorm (D : Finset ι → Prop) (hsing : ∀ i, D {i}) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (q : ℕ) : NormedAddCommGroup (ι →₀ ZMod q) :=
  (Packing.groupNorm D (1 : AddGroupNorm (ZMod q)) w 4 hsing hw (by norm_num)).toNormedAddCommGroup

namespace Packing

variable (m : AddGroupNorm R) [One R] {s : Finset ι} {n : ℕ}

/-- The squares of a tuple sum have total mass one, uniformly on its faces. -/
private theorem shape (hmone : m 1 = 1)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ))) :
    squares m w (∑ i ∈ s, Finsupp.single i 1) =
      fun i => if i ∈ s then (n : ℝ)⁻¹ else 0 := by
  funext i
  simp only [squares, coord, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ite_eq_left hi, hmone, mul_one, hws i hi, ← Real.rpow_two,
      ← Real.rpow_mul (Nat.cast_nonneg _), show -(1/2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one]
  · simp [hi]

private theorem part_sum (s t : Finset ι) (a : ℝ) :
    (∑ i ∈ t, if i ∈ s then a else 0) = ((s ∩ t).card : ℝ) * a := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm, Finset.sum_const,
    nsmul_eq_mul]

private theorem marked_power (hp : 2 < p) (hn : 0 < n) :
    ((n : ℝ) ^ (1/p - 1/2)) ^ p = (n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 < p := by linarith
  rw [← Real.rpow_mul hn'.le, show (1/p - 1/2) * p = 1 - p/2 by field_simp,
    Real.rpow_sub hn', Real.rpow_one, Real.inv_rpow hn'.le, div_eq_mul_inv]

private theorem singletons (hsing : ∀ i, D {i}) (s : Finset ι) :
    Admissible D (s.image singleton) := by
  constructor
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hsing i
  · intro t ht u hu hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.disjoint_singleton.mpr (fun hij => hne (congrArg singleton hij))

/-- Exact marked norm for either coefficient group. -/
theorem marked_length (hsing : ∀ i, D {i}) (hp : 2 < p) (hmone : m 1 = 1)
    (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ)))
    (hm : ∀ t, D t → (s ∩ t).card ≤ 1) :
    length D m w p (∑ i ∈ s, Finsupp.single i 1) = (n : ℝ) ^ (1/p - 1/2) := by
  have hp' : 0 < p := by linarith
  have he := shape w m hmone hws
  have hsum : (∑ i ∈ s, if i ∈ s then ((n : ℝ)⁻¹) ^ (p / 2) else 0) =
      (n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) := by rw [part_sum, Finset.inter_self, hs]
  apply le_antisymm
  · rw [← Real.rpow_le_rpow_iff (length_nonneg D m w p hp _) (by positivity) hp',
      marked_power p hp hn, ← hsum]
    apply length_pow_le D m w p hp
    intro u hu
    rw [he]
    refine le_trans ?_ (sum_packing_le hu s
      (fun i => if i ∈ s then ((n : ℝ)⁻¹) ^ (p / 2) else 0)
      (fun i => by split <;> positivity) (fun i hi => ite_eq_right hi))
    apply Finset.sum_le_sum
    intro t ht
    rw [part_sum, part_sum, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_le_one (Nat.cast_nonneg _) (by exact_mod_cast hm t (hu.1 t ht))
        (by linarith)) (by positivity)
  · rw [← Real.rpow_le_rpow_iff (by positivity) (length_nonneg D m w p hp _) hp',
      marked_power p hp hn, ← hsum]
    refine le_trans ?_ (energy_le D m w p hp _ (singletons D hsing s))
    rw [he, energy, Finset.sum_image Finset.singleton_injective.injOn]
    apply Finset.sum_le_sum
    intro i hi
    simp [hi]

/-- Exact unmarked norm for either coefficient group. -/
theorem unmarked_length (hp : 2 < p) (hmone : m 1 = 1)
    (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ))) (hu : D s) :
    length D m w p (∑ i ∈ s, Finsupp.single i 1) = 1 := by
  have hp' : 0 < p := by linarith
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he := shape w m hmone hws
  have hsum : (∑ i ∈ s, if i ∈ s then (n : ℝ)⁻¹ else 0) = 1 := by
    rw [part_sum, Finset.inter_self, hs, mul_inv_cancel₀ hn'.ne']
  apply le_antisymm
  · rw [← Real.rpow_le_rpow_iff (length_nonneg D m w p hp _) zero_le_one hp', Real.one_rpow]
    apply length_pow_le D m w p hp
    intro u hv
    rw [he]
    let f (i : ι) := if i ∈ s then (n : ℝ)⁻¹ else 0
    have hf : ∀ i, 0 ≤ f i := fun i => by unfold f; split <;> positivity
    have ht : ∀ t : Finset ι, 0 ≤ ∑ i ∈ t, f i := fun t => Finset.sum_nonneg fun i _ => hf i
    refine (sum_rpow_le (show 1 ≤ p/2 by linarith) u _ ht).trans ?_
    exact Real.rpow_le_one (Finset.sum_nonneg fun t _ => ht t)
      ((sum_packing_le hv s f hf (fun i hi => ite_eq_right hi)).trans hsum.le) (by positivity)
  · rw [← Real.rpow_le_rpow_iff zero_le_one (length_nonneg D m w p hp _) hp', Real.one_rpow]
    refine le_trans ?_ (energy_le D m w p hp _ (adm_singleton D s hu))
    rw [he, energy, Finset.sum_singleton, hsum, Real.one_rpow]

end Packing

variable {s : Finset ι} {n : ℕ}

theorem realMarked (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ)))
    (hm : ∀ t, D t → (s ∩ t).card ≤ 1) :
    letI := realNorm D hsing w hw p hp
    ‖∑ i ∈ s, Finsupp.single i (1 : ℝ)‖ ≤ (n : ℝ) ^ (1/p - 1/2) :=
  (Packing.marked_length D w p (normAddGroupNorm ℝ) hsing hp
    (show ‖(1 : ℝ)‖ = 1 from norm_one) hn hs hws hm).le

theorem realUnmarked (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ))) (hu : D s) :
    letI := realNorm D hsing w hw p hp
    1 ≤ ‖∑ i ∈ s, Finsupp.single i (1 : ℝ)‖ :=
  (Packing.unmarked_length D w p (normAddGroupNorm ℝ) hp
    (show ‖(1 : ℝ)‖ = 1 from norm_one) hn hs hws hu).ge

private theorem discrete_one (hq : q.Prime) : (1 : AddGroupNorm (ZMod q)) 1 = 1 := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  rw [AddGroupNorm.apply_one, ite_eq_right one_ne_zero]

theorem primeMarked (hq : q.Prime) (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ)))
    (hm : ∀ t, D t → (s ∩ t).card ≤ 1) :
    letI := primeNorm D hsing w hw q
    ‖∑ i ∈ s, Finsupp.single i (1 : ZMod q)‖ ≤ (n : ℝ) ^ (1/4 - 1/2 : ℝ) :=
  (Packing.marked_length D w 4 (1 : AddGroupNorm (ZMod q)) hsing (by norm_num)
    (discrete_one q hq) hn hs hws hm).le

theorem primeUnmarked (hq : q.Prime) (hn : 0 < n) (hs : s.card = n)
    (hws : ∀ i ∈ s, w i = (n : ℝ) ^ (-(1/2 : ℝ))) (hu : D s) :
    letI := primeNorm D hsing w hw q
    1 ≤ ‖∑ i ∈ s, Finsupp.single i (1 : ZMod q)‖ :=
  (Packing.unmarked_length D w 4 (1 : AddGroupNorm (ZMod q)) (by norm_num)
    (discrete_one q hq) hn hs hws hu).ge

end
end IU179

#print axioms IU179.realSpace
#print axioms IU179.primeNorm
#print axioms IU179.Packing.marked_length
#print axioms IU179.Packing.unmarked_length
#print axioms IU179.realMarked
#print axioms IU179.realUnmarked
#print axioms IU179.primeMarked
#print axioms IU179.primeUnmarked
