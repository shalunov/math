module

public import Avoid
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Floating entries of a product of finite simplexes. All weights, displacements
and row estimates use rational arithmetic.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered.Float

open Classical Finset

variable {I J U : Type*} [Fintype I] [Fintype J]

def form (w x : I → ℚ) := ∑ i, w i * x i

def fill (P : Finset I) (v : P → ℚ) (i : I) := if h : i ∈ P then v ⟨i,h⟩ else 0

set_option maxHeartbeats 600000 in
theorem direction (P : Finset I) (w : J → I → ℚ) (h : Fintype.card J < P.card) :
    ∃ d : I → ℚ, (∀ i ∉ P, d i = 0) ∧ (∃ i, d i < 0) ∧ ∀ j, form (w j) d = 0 := by
  let L : (P → ℚ) →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun x j => form (w j) (fill P x)
      map_add' := by
        intro x y
        ext j
        simp only [form, Pi.add_apply, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases m : i ∈ P <;> simp [fill, m, mul_add]
      map_smul' := by
        intro r x
        ext j
        simp only [form, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases m : i ∈ P <;> simp [fill, m, mul_left_comm] }
  obtain ⟨x,k,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simpa [Module.finrank_pi] using h))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have e : fill P x i.val = x i := dite_eq_left i.property
  have z (v) (hv : L v = 0) (n : fill P v i.val < 0) :
      ∃ d : I → ℚ, (∀ i ∉ P, d i = 0) ∧ (∃ i, d i < 0) ∧ ∀ j, form (w j) d = 0 :=
    ⟨fill P v,fun _ m => dite_eq_right m,⟨_,n⟩,fun j => congrFun hv j⟩
  change L x = 0 at k
  change x i ≠ 0 at hi
  rcases lt_or_gt_of_ne hi with a|a
  · exact z x k (e.trans_lt a)
  exact z (-x) (by rw [map_neg,k,neg_zero]) (by simp [fill,i.property,a])

def active (x : I → ℚ) := univ.filter (fun i => 0 < x i ∧ x i < 1)

theorem mem_active {x : I → ℚ} {i : I} : i ∈ active x ↔ 0 < x i ∧ x i < 1 := by
  simp [active]

theorem move {x d : I → ℚ} (nn : ∀ i, 0 ≤ x i) (fix : ∀ i ∉ active x, d i = 0)
    (neg : ∃ i, d i < 0) :
    ∃ t : ℚ, (∀ i, 0 ≤ x i + t * d i) ∧ active (fun i => x i + t*d i) ⊂ active x := by
  let B := univ.filter fun i => d i < 0
  have hb : B.Nonempty := by
    obtain ⟨i,hi⟩ := neg
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,h⟩ := B.exists_min_image (fun j => x j / (-d j)) hb
  have n : d i < 0 := (mem_filter.mp hi).2
  let t := x i / (-d i)
  have tp : 0 ≤ t := div_nonneg (nn i) (by linarith)
  refine ⟨t,?_,?_,?_⟩
  · intro j
    by_cases a : d j < 0
    · have b : t * (-d j) ≤ x j := (le_div_iff₀ (neg_pos.mpr a)).mp
        (h j (mem_filter.mpr ⟨mem_univ _,a⟩))
      linarith
    exact add_nonneg (nn _) (mul_nonneg tp (not_lt.mp a))
  · intro j hj
    by_contra c
    apply c
    rw [mem_active] at hj ⊢
    simpa only [fix j c,mul_zero,add_zero] using hj
  intro b
  have a := mem_active.mp (b (show i ∈ active x from
    by_contra fun c => n.ne (fix i c)))
  have r : t * (-d i) = x i := div_mul_cancel₀ _ (by linarith)
  linarith [a.1]

variable {M : ℚ}

def heavy (P : Finset I) (w : J → I → ℚ) (M : ℚ) :=
  univ.filter fun j => 2*M < ∑ i ∈ P, |w j i|

omit [Fintype I] in
theorem few (P : Finset I) (ne : P.Nonempty) (w : J → I → ℚ)
    (pos : 0 < M) (budget : ∀ i, ∑ j, |w j i| ≤ M) :
    2 * (heavy P w M).card < P.card := by
  by_cases h : (heavy P w M).Nonempty
  · have a : (heavy P w M).card • (2*M) < P.card • M := by
      calc
        _ = ∑ _j ∈ heavy P w M, 2*M := (sum_const _).symm
        _ < ∑ j ∈ heavy P w M, ∑ i ∈ P, |w j i| :=
          sum_lt_sum_of_nonempty h (fun j hj => (mem_filter.mp hj).2)
        _ = ∑ i ∈ P, ∑ j ∈ heavy P w M, |w j i| := sum_comm
        _ ≤ _ := sum_le_card_nsmul _ _ _ fun i _ =>
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans (budget i)
    simp only [nsmul_eq_mul] at a
    have b : 2*((heavy P w M).card : ℚ) < P.card :=
      lt_of_mul_lt_mul_right (by linarith) pos.le
    exact_mod_cast b
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
  exact card_pos.mpr ne

def slice (obj : I → U) (u : U) (i : I) : ℚ := if obj i = u then 1 else 0

def Simplex (obj : I → U) (x : I → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ u, form (slice obj u) x = 1

variable {obj : I → U} {x : I → ℚ}

theorem sliceSum (obj : I → U) (u : U) (x : I → ℚ) :
    form (slice obj u) x = ∑ i ∈ univ with obj i = u, x i := by
  simp [form, slice, sum_filter]

theorem Simplex.le_one (hx : Simplex obj x) (i : I) : x i ≤ 1 := by
  have a := hx.2 (obj i)
  rw [sliceSum] at a
  exact (single_le_sum (s := univ.filter (fun j => obj j = obj i)) (f := x)
    (fun _ _ => hx.1 _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)).trans a.le

theorem Simplex.partner (hx : Simplex obj x) (i : I) (hi : i ∈ active x) :
    ∃ j ∈ active x, obj j = obj i ∧ i ≠ j := by
  let s := univ.filter fun j => obj j = obj i
  have hi' : i ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have t : ∑ j ∈ s, x j = 1 := (sliceSum obj _ x).symm.trans (hx.2 _)
  have b : ∃ j ∈ s, j ≠ i ∧ x j ≠ 0 := by
    by_contra! n
    have eq := sum_eq_single_of_mem i hi' n
    exact (mem_active.mp hi).2.ne (eq.symm.trans t)
  obtain ⟨j,hj,ne,m⟩ := b
  refine ⟨j,mem_active.mpr ⟨lt_of_le_of_ne (hx.1 j) (Ne.symm m),?_⟩,
    (mem_filter.mp hj).2, Ne.symm ne⟩
  have c : x j + x i ≤ 1 := by
    have inc : ({j,i} : Finset I) ⊆ s := insert_subset hj (singleton_subset_iff.mpr hi')
    have := (sum_le_sum_of_subset_of_nonneg (f := x) inc (fun _ _ _ => hx.1 _)).trans t.le
    simpa [ne] using this
  linarith [(mem_active.mp hi).1]

theorem Simplex.size (hx : Simplex obj x) :
    2 * ((active x).image obj).card ≤ (active x).card := by
  let s := active x
  have p : ∀ i ∈ s, obj i ∈ s.image obj := fun i h => mem_image_of_mem obj h
  have eq := sum_fiberwise_of_maps_to p (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  rw [mul_comm]
  refine le_trans ?_ eq.le
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,ij,ne⟩ := hx.partner i hi
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,ij⟩,ne⟩

theorem form_move (w x d : I → ℚ) (t : ℚ) (h : form w d = 0) :
    form w (fun i => x i + t*d i) = form w x := by
  calc
    _ = form w x + t * form w d := by
      unfold form
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [h,mul_zero,add_zero]

theorem pivot (hx : Simplex obj x) (ne : (active x).Nonempty)
    (w : J → I → ℚ) (pos : 0 < M) (budget : ∀ i, ∑ j, |w j i| ≤ M) :
    ∃ y, Simplex obj y ∧ active y ⊂ active x ∧ (∀ i ∉ active x, y i = x i) ∧
      ∀ j ∈ heavy (active x) w M, form (w j) y = form (w j) x := by
  let A := (active x).image obj
  let B := heavy (active x) w M
  let r : A ⊕ B → I → ℚ := Sum.elim (fun a => slice obj a.val) (fun b => w b.val)
  have sm : Fintype.card (A ⊕ B) < (active x).card := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    have a : 2*A.card ≤ (active x).card := hx.size
    have b : 2*B.card < (active x).card := few _ ne w pos budget
    omega
  obtain ⟨d,out,neg,pres⟩ := direction (active x) r sm
  obtain ⟨t,nn,less⟩ := move hx.1 out neg
  refine ⟨_,⟨nn,fun u => ?_⟩,less,fun i h => by simp [out i h],fun j hj => ?_⟩
  · refine (form_move _ _ _ _ ?_).trans (hx.2 u)
    by_cases h : u ∈ A
    · exact pres (.inl ⟨u,h⟩)
    rw [sliceSum]
    refine sum_eq_zero (fun i hi => out i ?_)
    intro a
    exact h (mem_image.mpr ⟨i,a,(mem_filter.mp hi).2⟩)
  exact form_move _ _ _ _ (pres (.inr ⟨j,hj⟩))

theorem light {y : I → ℚ} (hx : Simplex obj x) (hy : Simplex obj y)
    (eq : ∀ i ∉ active x, y i = x i) (w : I → ℚ) :
    |form w y - form w x| ≤ ∑ i ∈ active x, |w i| := by
  unfold form
  rw [← sum_sub_distrib,sum_subset (subset_univ (active x))
    (f := fun i => w i*y i - w i*x i) (fun i _ hi => by rw [eq i hi,sub_self]) |>.symm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  have b : |y i - x i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy.1 i,hx.le_one i],by linarith [hx.1 i,hy.le_one i]⟩
  exact mul_le_of_le_one_right (abs_nonneg _) b

theorem finish (hx : Simplex obj x)
    (w : J → I → ℚ) (pos : 0 < M) (budget : ∀ i, ∑ j, |w j i| ≤ M) :
    ∃ y, Simplex obj y ∧ active y = ∅ ∧ (∀ i ∉ active x, y i = x i) ∧
      ∀ j, |form (w j) y - form (w j) x| ≤ 2*M := by
  induction b : (active x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : (active x).Nonempty
    · obtain ⟨y,hy,sub,fix,heavyEq⟩ := pivot hx h w pos budget
      have lt := card_lt_card sub
      obtain ⟨z,hz,done,stay,bound⟩ := ih _ (lt.trans_le b.le) hy rfl
      have same : ∀ i ∉ active x, z i = x i := fun i m =>
        (stay i (fun a => m (sub.1 a))).trans (fix i m)
      refine ⟨z,hz,done,same,fun j => ?_⟩
      by_cases p : 2*M < ∑ i ∈ active x, |w j i|
      · rw [← heavyEq j (mem_filter.mpr ⟨mem_univ _,p⟩)]
        exact bound j
      exact (light hx hz same (w j)).trans (not_lt.mp p)
    exact ⟨x,hx,not_nonempty_iff_eq_empty.mp h,fun _ _ => rfl,
      fun j => by rw [sub_self,abs_zero]; linarith⟩

variable {C : Type*} [Fintype C] [Fintype U] [Nonempty C]

omit [Nonempty C] in
theorem coordinate (u : U) (y : U × C → ℚ) :
    form (slice Prod.fst u) y = ∑ a, y (u,a) := by
  rw [form, Fintype.sum_prod_type, sum_comm]
  simp [slice, ite_mul]

theorem uniform :
    Simplex (Prod.fst : U × C → U) (fun _ => (Fintype.card C : ℚ)⁻¹) := by
  have c : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),fun u => ?_⟩
  rw [coordinate, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ c]

omit [Nonempty C] in
theorem integral (y : U × C → ℚ) (hy : Simplex Prod.fst y) (done : active y = ∅) :
    ∃ c : U → C, ∀ w : U × C → ℚ, form w y = ∑ u, w (u,c u) := by
  have t (u : U) : ∑ a, y (u,a) = 1 := by
    have h := hy.2 u
    rwa [coordinate] at h
  have p (u : U) : ∃ a, y (u,a) = 1 := by
    obtain ⟨a,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [t u]; exact one_ne_zero)
    by_contra! h
    have m := mem_active.mpr
      (show 0 < y (u,a) ∧ y (u,a) < 1 from
        ⟨lt_of_le_of_ne (hy.1 _) ne.symm,lt_of_le_of_ne (hy.le_one _) (h a)⟩)
    rw [done] at m
    exact notMem_empty _ m
  choose c hc using p
  refine ⟨c,fun w => ?_⟩
  rw [form,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_eq_single_of_mem (c u) (mem_univ _),hc,mul_one]
  intro a _ ne
  have b : y (u,a) + y (u,c u) ≤ 1 := by
    have h := (sum_le_sum_of_subset_of_nonneg (f := fun a => y (u,a))
      (subset_univ {a,c u}) (fun _ _ _ => hy.1 _)).trans (t u).le
    simpa [ne] using h
  rw [show y (u,a) = 0 by linarith [hy.1 (u,a),hc u],mul_zero]

/-- Beck–Fiala rounding for a finite family of multi-way choices.
The bound on a column fixes both the object and the symbol. -/
theorem round (w : J → U × C → ℚ) (pos : 0 < M) (budget : ∀ i, ∑ j, |w j i| ≤ M) :
    ∃ c : U → C, ∀ j,
      |(∑ u, w j (u,c u)) - (∑ i, w j i) / Fintype.card C| ≤ 2*M := by
  obtain ⟨y,hy,done,_,bound⟩ := finish uniform w pos budget
  obtain ⟨c,hc⟩ := integral y hy done
  refine ⟨c,fun j => ?_⟩
  simpa only [hc,show ∀ v : U × C → ℚ, form v (fun _ => (Fintype.card C : ℚ)⁻¹) =
    (∑ i, v i) / Fintype.card C from fun v => by rw [form,div_eq_mul_inv,sum_mul]] using bound j

end Weiss.Ordered.Float
end
end
