import IU1077StraightAction
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray DihedralGroup

def index : Bool → ℕ
  | false => 2
  | true => 3
def jump (k : Bool) := a (index k)
def skewStep := b (1,0,1)

theorem jump_mem (k) : jump k ∈ V.a.K := by
  refine ⟨jump k,?_⟩
  simp [jump,a,t,r,Cap.first]
theorem skew_mem : skewStep ∈ V.b.K := by
  refine ⟨skewStep,?_⟩
  simp [skewStep,b,x,y,z,second]

theorem jump_inj : Injective jump := by
  intro k l he
  have h := congrArg δ he
  rw [jump,jump,a_coords,a_coords] at h
  have hb : ∀ u v : Bool, (index u : ZMod 73) = index v → u = v := by decide +kernel
  exact hb k l (sr.inj h)

/-- Choose a reflection outside all nine paired panels. The other
endpoint cannot be two steps away either, by parity. -/
theorem far_a (g : E) (k : Bool) : Far (ab g) (ab (g*jump k)) := by
  have hp : parity (g*jump k) = !(parity g) := by
    unfold parity jump
    rw [map_mul,a_coords]
    cases δ g <;> rfl
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [← ab.inj h] at hp
    revert hp
    cases parity g <;> decide
  · intro h
    obtain ⟨i,hi⟩ := from_a h
    have he := congrArg δ (mul_left_cancel (ab.inj hi) : jump k = a (refl i))
    rw [jump,a_coords,a_coords] at he
    have ht : ∀ l : Bool, ∀ j : Slot, (index l : ZMod 73) ≠ offset j := by decide +kernel
    exact ht k i (sr.inj he)
  intro t h₁ h₂
  have h := h₁.color_eq.symm.trans h₂.color_eq
  simp only [color,hp] at h
  revert h
  cases parity g <;> decide

/-- This Heisenberg element has both noncentral projection and
nonzero central coordinate. It is in none of the nine cyclic rays. -/
theorem off_ray : ¬ray (η skewStep) := by
  rw [skewStep,b_coords]
  unfold ray vertical
  decide +kernel

theorem far_b (g : E) : Far (ba g) (ba (g*skewStep)) := by
  have hn : skewStep ≠ 1 := fun h => off_ray (by rw [h,map_one]; exact one_ray)
  refine ⟨fun h => hn (mul_left_cancel ((ba.inj h).symm.trans (mul_one _).symm)),?_,?_⟩
  · intro h
    obtain ⟨_,hh⟩ := from_b h
    contradiction
  intro t h₁ h₂
  obtain ⟨_,rfl⟩ := from_b h₁
  obtain ⟨_,he⟩ := from_b h₂
  have ht := (b_meet he).2
  rw [inv_mul_cancel_left] at ht
  exact off_ray (b_ray ht hn)

end Straight

end
end IU1077.Cap.Development
