module
public import Frozen
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count

variable {α β ι : Type} {r d : ℕ} {P Q : ℝ → α → Prop}

/-- Uniform upper bounds on all finite subsets at scale t. -/
def Small (r : ℕ) (P : ℝ → α → Prop) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ s : Finset α,
    (∀ x ∈ s, P t x) → (s.card : ℝ) ≤ C * t^r

theorem Small.mono (h : Small r P) (hsub : ∀ t x, Q t x → P t x) : Small r Q := by
  obtain ⟨C,hC,hh⟩ := h
  exact ⟨C,hC,fun t ht s hs => hh t ht s fun x hx => hsub t x (hs x hx)⟩

theorem Small.or (hp : Small r P) (hq : Small r Q) :
    Small r (fun t x => P t x ∨ Q t x) := by
  classical
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨D,hD,hq⟩ := hq
  refine ⟨C+D,by linarith,fun t ht s hs => ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (s := s) (P t),Nat.cast_add,add_mul]
  exact add_le_add (hp t ht _ fun _ h => (Finset.mem_filter.mp h).2)
    (hq t ht _ fun x h => (hs x (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2)

theorem Small.union (I : Finset ι) (A : ι → ℝ → α → Prop)
    (h : ∀ i ∈ I, Small r (A i)) :
    Small r (fun t x => ∃ i ∈ I, A i t x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,fun t ht s hs => ?_⟩
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hs x hx
    rw [this,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg zero_le_one (pow_nonneg (by linarith) _)
  | @insert i I hi ih =>
    simp_rw [Finset.exists_mem_insert]
    exact (h i (Finset.mem_insert_self ..)).or (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def ImageSmall (r : ℕ) (P : ℝ → α → Prop) (f : α → β) :=
  Small r (fun t b => ∃ x, P t x ∧ f x = b)

def Uniform (r : ℕ) (P : ℝ → α → Prop) (f : α → β) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ∀ s : Finset α,
    (∀ x ∈ s, P t x ∧ f x = b) → (s.card : ℝ) ≤ C * t^r

theorem ImageSmall.join {f : α → β} (h : ImageSmall r P f) (hu : Uniform d Q f)
    (sub : ∀ t x, Q t x → P t x) : Small (r+d) Q := by
  classical
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hu⟩ := hu
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,fun t ht s hs => ?_⟩
  have hm : MapsTo f (↑s) (↑(s.image f)) := fun x hx => Finset.mem_image_of_mem _ hx
  have him := h t ht (s.image f) (by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x,sub t x (hs x hx),rfl⟩)
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ s.image f, D * t ^ d := Finset.sum_le_sum fun b _ =>
        hu t ht b _ fun x hx => ⟨hs x (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    _ = ((s.image f).card : ℝ) * (D * t^d) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (C*t^r)*(D*t^d) := mul_le_mul_of_nonneg_right him
      (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
    _ = _ := by rw [pow_add]; ring

theorem const_bound {s : Finset α} {C : ℕ} (h : s.card ≤ C) {t : ℝ} (ht : 1 ≤ t) (r : ℕ) :
    (s.card : ℝ) ≤ (C+1:ℝ) * t^r := by
  have hh : (s.card : ℝ) ≤ C := by exact_mod_cast h
  exact (show (s.card : ℝ) ≤ (C+1:ℝ) by linarith).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))

end EAC.ResultI.Count
end
