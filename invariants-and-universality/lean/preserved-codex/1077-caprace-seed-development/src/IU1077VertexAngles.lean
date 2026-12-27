import IU1077LinkTransport
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G] (f : E →* G)

def steps : V → ℕ
  | .a => 6
  | .b | .c _ => 4

/-- A point-to-point traversal counts two edges of the original link
at a and b. At c it travels from one subdivision midpoint through a
coset vertex to the next midpoint, two half-edges. -/
def lengthUnit : V → ℕ
  | .a | .b => 2
  | .c _ => 1

/-- Angle in twelfths of π. -/
def angle : V → ℕ
  | .a => 2
  | .b => 3
  | .c _ => 6

theorem panel_c (i : Slot) : panel (.c i) = C i := by
  funext j
  change Bool at j
  cases j <;> rfl

theorem table (v : V) : Girth (panel v) (2*steps v) := by
  cases v with
  | a => exact local_girth.1
  | b => exact local_girth.2.1
  | c i => rw [panel_c]; exact local_girth.2.2 i

theorem corner_start {v x h k d n} (h₀ : Around f v x h d n k) : Corner f v x h d := by
  cases h₀ <;> assumption

theorem lower_bound (hf : faithful f) {v x h d n} (w : Around f v x h d n h) : steps v ≤ n := by
  obtain ⟨g,hg⟩ := hub_exists f (corner_start f w)
  obtain ⟨i,a,ha,hs,he,_⟩ := around_segment f w g hg
  have h₁ : f a = 1 :=
    mul_left_cancel ((hub_injective f v (he.symm.trans hg)).trans (mul_one _).symm)
  have h₂ := hf v a ha h₁
  have hw := realize hs 1
  rw [h₂,mul_one] at hw
  exact Nat.le_of_mul_le_mul_left ((table v).1 hw) (by decide)

theorem sharp (hf : faithful f) (v : V) (g : G) :
    ∃ d, Around f v (node f v g) (hub f v g) d (steps v) (hub f v g) := by
  obtain ⟨L,n,h,he⟩ := (table v).2
  have hs := relative h
  rw [inv_mul_cancel,show n = steps v by omega] at hs
  have hw := segment_around f hf hs g
  rw [map_one,mul_one] at hw
  exact ⟨_,hw⟩

def ActualGirth (v : V) (g : G) (k : ℕ) : Prop :=
  (∀ h d n, Around f v (node f v g) h d n h → k ≤ lengthUnit v * n) ∧
    ∃ h d n, Around f v (node f v g) h d n h ∧ lengthUnit v * n = k

theorem actual (hf : faithful f) (v : V) (g : G) :
    ActualGirth f v g (lengthUnit v * steps v) := by
  obtain ⟨d,hd⟩ := sharp f hf v g
  exact ⟨fun _ _ _ h => Nat.mul_le_mul_left _ (lower_bound f hf h),_,_,_,hd,rfl⟩

theorem local_angles (hf : faithful f) {v x h d n} (w : Around f v x h d n h) :
    24 ≤ angle v * (lengthUnit v * n) := by
  have hm := Nat.mul_le_mul_left (angle v) (Nat.mul_le_mul_left (lengthUnit v) (lower_bound f hf w))
  exact le_trans (by cases v <;> exact le_rfl) hm

theorem development_girth (g : E) :
    ActualGirth up .a g 12 ∧ ActualGirth up .b g 8 ∧ ∀ i, ActualGirth up (.c i) g 4 :=
  ⟨actual up upstairs_faithful .a g,actual up upstairs_faithful .b g,
   fun i => actual up upstairs_faithful (.c i) g⟩

theorem quotient_girth (g : Q) :
    ActualGirth ρ .a g 12 ∧ ActualGirth ρ .b g 8 ∧ ∀ i, ActualGirth ρ (.c i) g 4 :=
  ⟨actual ρ quotient_faithful .a g,actual ρ quotient_faithful .b g,
   fun i => actual ρ quotient_faithful (.c i) g⟩

end Incidence

end
end IU1077.Cap.Development
