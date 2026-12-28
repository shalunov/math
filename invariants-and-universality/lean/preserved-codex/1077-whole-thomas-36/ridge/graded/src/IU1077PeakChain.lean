import IU1077HurwitzPeak
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

variable {I : Type} (r : I → F₂)

def Rises (u : Disk I) :=
  ∀ l a b t, u = l ++ a::b::t →
    FreeGroup.norm (a.word r) < FreeGroup.norm (a.word r*b.word r) ∧
    FreeGroup.norm (b.word r) < FreeGroup.norm (a.word r*b.word r)

theorem rises_head {a : Cell I} {u : Disk I}
    (pos : ∀ c ∈ a::u, 0 < FreeGroup.norm (c.word r)) (k : Rises r (a::u)) :
    Head (a.word r) (boundary r (a::u)) := by
  induction u generalizing a with
  | nil =>
    rw [bd_cons,bd_nil,mul_one]
    have q := pos a mem_cons_self
    unfold FreeGroup.norm at q
    exact ⟨_,prefix_rfl,prefix_rfl,by unfold FreeGroup.norm; omega⟩
  | cons b v ih =>
    obtain ⟨l,m⟩ := k [] a b v rfl
    rw [bd_cons]
    apply head_step l m
    apply ih
    · exact fun _ h => pos _ (mem_cons_of_mem _ h)
    rintro l' x y t e
    exact k (a::l') x y t (by rw [e]; rfl)

theorem sphere_peak {u : Disk I} (ne : u ≠ [])
    (pos : ∀ c ∈ u, 0 < FreeGroup.norm (c.word r)) (cl : boundary r u = 1) :
    ∃ l a b t, u = l ++ a::b::t ∧
      ¬ (FreeGroup.norm (a.word r) < FreeGroup.norm (a.word r*b.word r) ∧
        FreeGroup.norm (b.word r) < FreeGroup.norm (a.word r*b.word r)) := by
  by_contra! h
  cases u with
  | nil => contradiction
  | cons a u =>
    obtain ⟨v,_,hv,l⟩ := rises_head r pos h
    rw [cl,toWord_one,prefix_nil] at hv
    rw [hv,length_nil] at l
    omega

end
end IU1077.Graded.Cancellation
