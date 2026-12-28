import IU1077PeakChain
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

variable {I : Type} (r : I → F₂)

def load (u : Disk I) := (u.map (fun c => FreeGroup.norm (c.word r))).sum

theorem load_at (l : Disk I) (a b : Cell I) (v : Disk I) :
    load r (l ++ a::b::v) = load r l + (FreeGroup.norm (a.word r) +
      (FreeGroup.norm (b.word r) + load r v)) := by simp only [load,map_append,map_cons,sum_append,sum_cons]

theorem lift_shortest (w : Disk I) : ∃ u, Slides r w u ∧
    ∀ v, Slides r u v → load r u ≤ load r v := by
  have ex : ∃ n, ∃ u, Slides r w u ∧ load r u = n := ⟨_,_,.refl w,rfl⟩
  obtain ⟨u,h,e⟩ := Nat.find_spec ex
  exact ⟨_,h,fun v k => e.le.trans (Nat.find_min' ex ⟨v,h.trans k,rfl⟩)⟩

theorem slide_support {u v : Disk I} (s : Slides r u v) (P : I → Prop) :
    (∀ c ∈ u, P c.idx) ↔ (∀ c ∈ v, P c.idx) := by
  induction s with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | symm _ a => exact a.symm
  | swap a b l t => simp only [List.forall_mem_append, List.forall_mem_cons]; tauto

theorem slide_length {u v : Disk I} (s : Slides r u v) : u.length = v.length := by
  induction s with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | symm _ a => exact a.symm
  | swap => simp

theorem no_decrease {l v : Disk I} {a b : Cell I}
    (h : ∀ w, Slides r (l ++ a::b::v) w → load r (l ++ a::b::v) ≤ load r w) :
    FreeGroup.norm (a.word r) ≤ FreeGroup.norm ((b.word r)⁻¹*a.word r*b.word r) ∧
    FreeGroup.norm (b.word r) ≤ FreeGroup.norm (a.word r*b.word r*(a.word r)⁻¹) := by
  constructor
  · let c := {a with path := (b.word r)⁻¹*a.path}
    have g : Slides r (l ++ b::c::v) (l ++ a::b::v) := by
      simpa only [c,mul_inv_cancel_left] using Slides.swap (r := r) b c l v
    have e : c.word r = (b.word r)⁻¹*a.word r*b.word r := by simp [c,Cell.word,mul_assoc]
    have t := h _ g.symm
    rw [load_at,load_at,e] at t
    omega
  have t := h _ (.swap a b l v)
  have e : ({b with path := a.word r*b.path} : Cell I).word r = a.word r*b.word r*(a.word r)⁻¹ :=
    by simp only [Cell.word,mul_assoc,mul_inv_rev]
  rw [load_at,load_at,e] at t
  omega

end
end IU1077.Graded.Cancellation
