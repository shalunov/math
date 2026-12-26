import IU1077CanonicalLimit
set_option autoImplicit false
namespace IU1077.Graded
open Presentation
variable {I : Type} (r : I → F₂)

theorem add_left {u v : Disk I} (h : Slides r u v) (a : Disk I) :
    Slides r (a++u) (a++v) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂
  | symm _ ih => exact .symm ih
  | swap c d x y => simpa only [List.append_assoc] using Slides.swap (r := r) c d (a++x) y

/-- Slide an entire intervening disk past the second cell. The order
of multiplication of its boundary transport matters. -/
theorem move_across (w : Disk I) (c : Cell I) (b : Disk I) :
    Slides r (w ++ c :: b) ({c with path := boundary r w*c.path} :: (w++b)) := by
  induction w with
  | nil => simp only [List.nil_append,bd_nil,one_mul]; exact .refl _
  | cons x w ih =>
    have h := add_left r ih [x]
    simp only [List.cons_append,List.nil_append] at h
    simp only [List.cons_append,bd_cons,mul_assoc]
    exact .trans h (.swap x _ [] _)

namespace Parameters
open Function Set Subgroup
variable (P : Parameters)

theorem across {k : ℕ} {i : P.Label} {s : Bool} {u v z : F₂} {a b w : Disk P.Label}
    (hi : P.rank i = k+1) (hz : Commute z (P.relator i))
    (he : P.q k (u*z) = P.q k (boundary P.relator w*v)) :
    GradedPair P.relator P.rank
      (a ++ (⟨i,s,u⟩ : Cell P.Label) :: (w ++ ⟨i,!s,v⟩ :: b)) := by
  refine ⟨a,w++b,i,s,u,boundary P.relator w*v,z,?_,hz,?_⟩
  · exact add_left P.relator
      (add_left P.relator (move_across P.relator w ⟨i,!s,v⟩ b) [⟨i,s,u⟩]) a
  rw [hi,← P.before]
  apply (QuotientGroup.eq_one_iff _).mp
  change P.q k _ = 1
  rw [map_mul,map_mul,map_inv,← he,map_mul,map_inv,inv_mul_cancel_left,mul_inv_cancel]

theorem transparent {k : ℕ} {w : Disk P.Label}
    (hl : ∀ c ∈ w, P.rank c.idx ≤ k) : P.q k (boundary P.relator w) = 1 := by
  induction w with
  | nil => rw [bd_nil,map_one]
  | cons c w ih =>
    have hk := hl c (List.mem_cons_self)
    have hr : P.q k (P.relator c.idx) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      exact subset_normalClosure ⟨_,(P.catalog_iff c.idx k).mpr hk,rfl⟩
    have hw := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rw [bd_cons,map_mul,hw,mul_one,Cell.word,map_mul,map_mul,map_inv]
    cases c.pos
    · change P.q k c.path * P.q k (P.relator c.idx)⁻¹ * _ = 1
      rw [map_inv,hr,inv_one,mul_one,mul_inv_cancel]
    change P.q k c.path * P.q k (P.relator c.idx) * _ = 1
    rw [hr,mul_one,mul_inv_cancel]

theorem new_key {k : ℕ} {i : P.Label} (hi : P.rank i = k+1) :
    i.val ∈ P.newAt (P.catalog k) (k+1) := by
  obtain ⟨j,hj,he⟩ := P.occurs i
  rw [hi] at hj
  exact Nat.succ.inj hj ▸ he

end Parameters
end IU1077.Graded
