module

public import Round

/-!
A matrix for marked subfamilies. One point contributes to at most one
target part for each suffix and symbol. The rows are counted before the
symbol is chosen, so they may depend on all earlier ranks.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered.Weighted

open Classical Set

variable {X O C T Y : Type*} [Fintype O] [Fintype C] [Fintype T]
    {A : Set X} {H : ℕ}

def bit (p : Prop) : ℚ := if p then 1 else 0

theorem bit_pos (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> simp

theorem bit_mono {p r : Prop} (h : p → r) : bit p ≤ bit r := by
  by_cases m : p
  · simp [bit,m,h m]
  simp only [bit,m,ite_false]
  exact bit_pos _

theorem bit_card [Fintype A] (p : X → Prop) :
    (∑ x : A, bit (p x)) = (({x | x ∈ A ∧ p x}.ncard : ℕ) : ℚ) := by
  have eq : {x : A | p x}.ncard = {x | x ∈ A ∧ p x}.ncard := by
    rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ A)))]
    congr 1
    ext x
    exact ⟨fun ⟨a,h,e⟩ => e ▸ ⟨a.property,h⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [← eq,ncard_eq_toFinset_card _ (toFinite _)]
  simp only [bit,Finset.sum_boole]
  congr 2
  ext x
  simp

variable [Fintype Y] [Fintype A]
variable (key : X → O) (tag : T → X → Y) (mark : T → C → X → Prop)
    (w : T → ℚ)

def coeff (A : Set X) [Fintype A] (j : T × C × Y) (i : O × C) : ℚ :=
  w j.1 * ∑ x : A, bit (key x = i.1 ∧ i.2 = j.2.1 ∧
    tag j.1 x = j.2.2 ∧ mark j.1 j.2.1 x)

omit [Fintype O] [Fintype C] [Fintype T] [Fintype Y] in
theorem positive (hw : ∀ t, 0 < w t) (j : T × C × Y) (i : O × C) :
    0 ≤ coeff key tag mark w A j i :=
  mul_nonneg (hw _).le (Finset.sum_nonneg fun _ _ => bit_pos _)

omit [Fintype O] [Fintype T] in
theorem atom (i : O × C) (t : T) (x : X) :
    (∑ c : C, ∑ y : Y, bit (key x = i.1 ∧ i.2 = c ∧ tag t x = y ∧ mark t c x)) ≤
      bit (key x = i.1) := by
  calc
    _ ≤ ∑ c : C, ∑ y : Y, bit (key x = i.1 ∧ i.2 = c ∧ tag t x = y) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        bit_mono fun h => ⟨h.1,h.2.1,h.2.2.1⟩
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem i.2 (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (tag t x) (Finset.mem_univ _)]
        · simp
        intro y _ ne
        simp [bit,ne.symm]
      intro c _ ne
      simp [bit,ne.symm]

omit [Fintype O] in
theorem column (hw : ∀ t, 0 < w t) (budget : ∑ t, w t ≤ 2)
    (size : ∀ o, {x | x ∈ A ∧ key x = o}.ncard ≤ H) (i : O × C) :
    ∑ j, |coeff key tag mark w A j i| ≤ 2*(H : ℚ) := by
  simp only [abs_of_nonneg (positive key tag mark w hw _ i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _))
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [Fintype.sum_prod_type]
  simp only [coeff, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw t).le
  calc
    _ = ∑ x : A, ∑ c : C, ∑ y : Y,
        bit (key x = i.1 ∧ i.2 = c ∧ tag t x = y ∧ mark t c x) := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
    _ ≤ ∑ x : A, bit (key x = i.1) := Finset.sum_le_sum fun _ _ => atom key tag mark i t _
    _ ≤ (H : ℚ) := by rw [bit_card (A := A) (fun x => key x = i.1)]; exact_mod_cast size _

theorem only {I : Type*} [Fintype I] (x : I) (p : I → Prop) :
    (∑ i, bit (x = i ∧ p i)) = bit (p x) := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  intro i _ ne
  simp [bit,ne.symm]

omit [Fintype C] [Fintype Y] [Fintype T] in
theorem selected (f : O → C) (t : T) (c : C) (y : Y) :
    (∑ o : O, coeff key tag mark w A (t,c,y) (o,f o)) =
    w t * ({x | x ∈ A ∧ f (key x) = c ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) := by
  simp only [coeff,← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Eq.trans ?_ (bit_card (A := A) (fun x => f (key x) = c ∧ tag t x = y ∧ mark t c x))
  exact Finset.sum_congr rfl fun x _ => only (key x) (fun o => f o = c ∧ tag t x = y ∧ mark t c x)

omit [Fintype Y] [Fintype T] in
theorem total (t : T) (c : C) (y : Y) :
    (∑ i, coeff key tag mark w A (t,c,y) i) =
    w t * ({x | x ∈ A ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) := by
  simp only [coeff,← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Eq.trans ?_ (bit_card (A := A) (fun x => tag t x = y ∧ mark t c x))
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (key x,c) (Finset.mem_univ _)]
  · simp
  rintro ⟨o,c'⟩ _ ne
  by_cases e : key x = o
  · subst o
    have v : c' ≠ c := fun h => ne (by rw [h])
    simp [bit,v]
  simp [bit,e]

variable [Nonempty C]

theorem rows (hw : ∀ t, 0 < w t) (budget : ∑ t, w t ≤ 2) (pos : 0 < H)
    (size : ∀ o, {x | x ∈ A ∧ key x = o}.ncard ≤ H) :
    ∃ f : O → C, ∀ t c y,
      w t * ({x | x ∈ A ∧ f (key x) = c ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) ≤
      w t * ({x | x ∈ A ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) / Fintype.card C + 4 * H := by
  have h : 0 < (H : ℚ) := by exact_mod_cast pos
  obtain ⟨f,r⟩ := Float.round _ (by positivity)
    (column key tag mark w hw budget size)
  refine ⟨f,fun t c y => ?_⟩
  have a := (abs_le.mp (r (t,c,y))).2
  rw [selected,total] at a
  linarith

omit [Fintype Y] in
theorem targets (tag : T → X → Y)
    (hw : ∀ t, 0 < w t) (budget : ∑ t, w t ≤ 2) (pos : 0 < H)
    (size : ∀ o, {x | x ∈ A ∧ key x = o}.ncard ≤ H) :
    ∃ f : O → C, ∀ t c y,
      w t * ({x | x ∈ A ∧ f (key x) = c ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) ≤
      w t * ({x | x ∈ A ∧ tag t x = y ∧ mark t c x}.ncard : ℚ) / Fintype.card C + 4 * H := by
  let Z := Set.range (fun p : T × A => tag p.1 p.2)
  let _ : Fintype Z := (finite_range _).fintype
  let u (t : T) (x : X) : Option Z :=
    if h : x ∈ A then some ⟨tag t x,⟨(t,⟨x,h⟩),rfl⟩⟩ else none
  obtain ⟨f,r⟩ := rows key u mark w hw budget pos size
  refine ⟨f,fun t c y => ?_⟩
  by_cases h : y ∈ Z
  · have eq (x) (hx : x ∈ A) : tag t x = y ↔ u t x = some ⟨y,h⟩ := by
      simp [u,hx,Subtype.ext_iff]
    have a := r t c (some ⟨y,h⟩)
    have b (P : X → Prop) :
        {x | x ∈ A ∧ P x ∧ tag t x = y ∧ mark t c x} =
          {x | x ∈ A ∧ P x ∧ u t x = some ⟨y,h⟩ ∧ mark t c x} := by
      ext x
      exact and_congr_right fun hx => and_congr_right fun _ => and_congr_left' (eq x hx)
    have d : {x | x ∈ A ∧ tag t x = y ∧ mark t c x} =
          {x | x ∈ A ∧ u t x = some ⟨y,h⟩ ∧ mark t c x} := by
      simpa using b (fun _ => True)
    rwa [b (fun x => f (key x) = c),d]
  have e : {x | x ∈ A ∧ f (key x) = c ∧ tag t x = y ∧ mark t c x} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact h ⟨(t,⟨x,hx.1⟩),hx.2.2.1⟩
  rw [e,ncard_empty,Nat.cast_zero,mul_zero]
  have := hw t
  positivity

end Weiss.Ordered.Weighted
end
end
