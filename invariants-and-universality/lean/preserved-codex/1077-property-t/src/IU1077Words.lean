import IU1077Protect
import Mathlib.GroupTheory.Schreier
set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Set Function Subgroup

namespace Cap
theorem seed_fg : Group.FG Seed := by
  have : Finite Letter := by
    let f : Letter → Fin 5
      | .X => 0 | .Y => 1 | .Z => 2 | .T => 3 | .R => 4
    apply Finite.of_injective f
    intro i j
    cases i <;> cases j <;> first | exact fun _ => rfl | decide
  have : Group.FG E := Group.fg_iff.mpr ⟨range gen,PresentedGroup.closure_range_of rels,
    finite_range _⟩
  have := seed_index
  exact Seed.fg_of_index_ne_zero
end Cap

structure Alphabet (G : Type) [Group G] where
  S : Set G
  generates : closure S = ⊤
  finite : S.Finite

def Cap.seedWords : Alphabet Cap.Seed :=
  let h := Group.fg_iff.mp Cap.seed_fg
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

namespace Alphabet
variable {G : Type} [Group G] (W : Alphabet G)
def letters := (W.S ∪ W.S⁻¹) ∪ {1}
def ball (n : ℕ) : Set G := W.letters ^ n

theorem mono : Monotone W.ball := by
  intro i j h
  exact pow_subset_pow_right (Or.inr rfl) h

theorem ball_finite (n : ℕ) : (W.ball n).Finite := by
  unfold ball
  induction n with
  | zero => rw [pow_zero]; exact finite_singleton _
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ((W.finite.union W.finite.inv).union (finite_singleton _))

theorem ball_mul {x y : G} {i j : ℕ} (hx : x ∈ W.ball i) (hy : y ∈ W.ball j) :
    x*y ∈ W.ball (i+j) := by
  rw [ball,pow_add]
  exact mul_mem_mul hx hy

theorem ball_inv {x : G} {n : ℕ} (hx : x ∈ W.ball n) : x⁻¹ ∈ W.ball n := by
  unfold ball at *
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at *
    exact congrArg Inv.inv hx |>.trans inv_one
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
    rw [pow_succ',mul_inv_rev]
    apply mul_mem_mul _ (ih hu)
    rcases hv with (h|h)|h
    · exact Or.inl (Or.inr (mem_inv.mpr (by simpa using h)))
    · exact Or.inl (Or.inl (mem_inv.mp h))
    · exact Or.inr (show v⁻¹ = 1 from by rw [show v = 1 from h,inv_one])

theorem exhaust (x : G) : ∃ n, x ∈ W.ball n := by
  have hx : x ∈ closure W.S := by rw [W.generates]; trivial
  induction hx using closure_induction with
  | mem x h => exact ⟨1,by rw [ball,pow_one]; exact Or.inl (Or.inl h)⟩
  | one => exact ⟨0,by rw [ball,pow_zero,mem_one]⟩
  | mul x y _ _ hi hj =>
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := hj
    exact ⟨i+j,W.ball_mul hi hj⟩
  | inv x _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,W.ball_inv hi⟩

theorem finite_request {F : Set G} (hf : F.Finite) (i : ℕ) :
    ∃ n ≥ i, F ⊆ W.ball n := by
  choose l hl using W.exhaust
  obtain ⟨m,hm⟩ := (hf.image l).exists_le
  exact ⟨max i m,le_max_left _ _,fun x hx =>
    W.mono (le_trans (hm _ (mem_image_of_mem _ hx)) (le_max_right i m)) (hl x)⟩

include W in
/-- Actual original elements, pairs and lists of elements indexed before
taking any quotients. -/
theorem enumerate :
    ∃ e : ℕ → G, ∃ p : ℕ → G × G, ∃ l : ℕ → List G,
      Surjective e ∧ Surjective p ∧ Surjective l := by
  have : Group.FG G := Group.fg_iff.mpr ⟨W.S,W.generates,W.finite⟩
  have := countable_fg G
  obtain ⟨e,he⟩ := exists_surjective_nat G
  obtain ⟨p,hp⟩ := exists_surjective_nat (G × G)
  obtain ⟨l,hl⟩ := exists_surjective_nat (List G)
  exact ⟨e,p,l,he,hp,hl⟩

theorem radii (A : Tower G) (e : ℕ → G) :
    ∃ r : ℕ → ℕ, (∀ i, i ≤ r i) ∧
      ∀ i, A.tests e W.ball i ⊆ W.ball (r i) := by
  choose r h using fun i => W.finite_request (A.finite_tests e W.ball_finite i) i
  exact ⟨r,fun i => (h i).1,fun i => (h i).2⟩

end Alphabet
end
end IU1077
