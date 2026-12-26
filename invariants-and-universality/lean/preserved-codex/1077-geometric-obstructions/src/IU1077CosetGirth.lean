import IU1077HeisenbergLink
set_option autoImplicit false
namespace IU1077.Cap.Development
open Subgroup
noncomputable section
variable {I : Type} {P : I → Subgroup E}

/-- The vertex of the second type is an actual tagged left coset,
with different representatives of a given coset identified. -/
@[ext] structure Line (P : I → Subgroup E) where
  tag : I
  pts : Set E
  isCoset : ∃ u : E, pts = {v | u⁻¹*v ∈ P tag}

def through (P : I → Subgroup E) (i : I) (u : E) : Line P :=
  ⟨i,{v | u⁻¹*v ∈ P i},u,rfl⟩

theorem anchor (L : Line P) {x : E} (hx : x ∈ L.pts) :
    L = through P L.tag x := by
  apply Line.ext
  · rfl
  obtain ⟨u,hu⟩ := L.isCoset
  rw [hu] at hx ⊢
  change u⁻¹*x ∈ P L.tag at hx
  ext v
  change u⁻¹*v ∈ P L.tag ↔ x⁻¹*v ∈ P L.tag
  constructor
  · intro hv
    simpa [mul_assoc] using (P L.tag).mul_mem ((P L.tag).inv_mem hx) hv
  intro hv
  simpa [mul_assoc] using (P L.tag).mul_mem hx hv

theorem in_coset {L : Line P} {x y : E} (hx : x ∈ L.pts) (hy : y ∈ L.pts) :
    x⁻¹*y ∈ P L.tag := by
  rw [anchor L hx] at hy
  exact hy

theorem distinguish {L M : Line P} {y : E} (hy : y ∈ L.pts) (hy' : y ∈ M.pts)
    (h : L ≠ M) : L.tag ≠ M.tag := by
  intro he
  exact h ((anchor L hy).trans ((congrArg (fun i => through P i y) he).trans (anchor M hy').symm))

/-- Alternating walks in the incidence graph with no immediate reversals.
The index n counts traversed cosets, so there are 2n edges. -/
inductive Walk (P : I → Subgroup E) : E → Line P → ℕ → E → Prop
  | last {u v L} : u ∈ L.pts → v ∈ L.pts → u ≠ v → Walk P u L 1 v
  | next {u v w L M n} : u ∈ L.pts → v ∈ L.pts → u ≠ v → L ≠ M →
      Walk P v M n w → Walk P u L (n+1) w

theorem start {u v L n} (h : Walk P u L n v) : u ∈ L.pts := by
  cases h <;> assumption

theorem relative {u v L n} (h : Walk P u L n v) :
    Segment P L.tag n (u⁻¹*v) := by
  induction h with
  | last hu hv hne => exact .single (in_coset hu hv) (mt inv_mul_eq_one.mp hne)
  | @next u v w L M n hu hv hne hLM ht ih =>
    have hs := Segment.cons (in_coset hu hv) (mt inv_mul_eq_one.mp hne)
      (distinguish hv (start ht) hLM) ih
    simpa [mul_assoc] using hs

theorem realize {i n g} (h : Segment P i n g) (u : E) :
    Walk P u (through P i u) n (u*g) := by
  induction h generalizing u with
  | @single i g hg hn =>
    exact .last (show u⁻¹*u ∈ P i by simp) (show u⁻¹*(u*g) ∈ P i by simpa)
      (fun e => hn (mul_left_cancel ((mul_one u).trans e)).symm)
  | @cons i j g h n hg hn hij _ ih =>
    rw [← mul_assoc]
    exact Walk.next (v := u*g) (M := through P j (u*g)) (show u⁻¹*u ∈ P i by simp) (show u⁻¹*(u*g) ∈ P i by simpa)
      (fun e => hn (mul_left_cancel ((mul_one u).trans e)).symm)
      (fun e => hij (congrArg Line.tag e)) (ih _)

def Girth (P : I → Subgroup E) (k : ℕ) :=
  (∀ {u L n}, Walk P u L n u → k ≤ 2*n) ∧ ∃ L n, Walk P 1 L n 1 ∧ k = 2*n

theorem girth_of {k : ℕ} (hb : LinkBound P k) {i} (hc : Segment P i k 1) :
    Girth P (2*k) := by
  constructor
  · intro u L n hw
    have hle : k ≤ n := le_of_not_gt fun h => hb (relative hw) h (inv_mul_cancel _)
    omega
  refine ⟨through P i 1,k,?_,rfl⟩
  simpa using realize hc 1

end
end IU1077.Cap.Development
