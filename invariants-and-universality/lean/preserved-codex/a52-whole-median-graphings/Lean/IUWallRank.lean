import IUInterval
/-!
A crossing family gives an actual isometric cube. On the interval
joining opposite corners, reverse all strict predecessors of our
family and freely vary the walls in the family itself.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
variable {C : G.ConnectedComponent}

variable (M : Median G) {D : ℕ}
include M

theorem crossbound (hD : CubeBound G D) (F : Finset (H C))
    (hF : ∀ h ∈ F, ∀ k ∈ F, h ≠ k → Cross h.val k.val) : F.card ≤ D := by
  obtain ⟨p,hp⟩ := C.nonempty_supp
  let p₀ : V C := ⟨p,hp⟩
  obtain ⟨x,hx⟩ := median_helly (medianOp M) p₀ F Subtype.val
    (fun h _ => majority M h) (by
      intro h hh k hk
      by_cases t : h = k
      · subst k
        obtain ⟨x,hx⟩ := h.property.1
        exact ⟨x,hx,hx⟩
      · exact (hF h hh k hk t).1)
  obtain ⟨y,hy⟩ := median_helly (medianOp M) p₀ F (fun h => (bar h).val)
    (fun h _ => majority M (bar h)) (by
      intro h hh k hk
      by_cases t : h = k
      · subst k
        obtain ⟨x,hx⟩ := h.property.2.1
        exact ⟨x,hx,hx⟩
      · exact (hF h hh k hk t).2.2.2)
  have sub : F ⊆ cuts M x y := fun h hh => (cut_iff M).mpr ⟨hx h hh,hy h hh⟩
  let P := (cuts M x y).filter (fun k => ∃ h ∈ F, k < h)
  have dis (k : H C) (hk : k ∈ F) : k ∉ P := by
    intro hP
    obtain ⟨_,h,hh,hlt⟩ := mem_filter.mp hP
    obtain ⟨z,hz,hn⟩ := (hF k hk h hh hlt.ne).2.1
    exact hn (hlt.le hz)
  have obtainV (A : Finset (H C)) : ∃ z, cuts M x z = P ∪ (A ∩ F) := by
    apply interval M x y
    · exact union_subset (filter_subset _ _) (Subset.trans (inter_subset_right) sub)
    · intro h hh k hk hle
      by_cases eq : k = h
      · exact eq.symm ▸ hh
      apply mem_union_left
      refine mem_filter.mpr ⟨hk,?_⟩
      rcases mem_union.mp hh with q | q
      · obtain ⟨_,u,hu,hl⟩ := mem_filter.mp q
        exact ⟨u,hu,lt_of_le_of_lt hle hl⟩
      · exact ⟨h,(mem_inter.mp q).2,lt_of_le_of_ne hle eq⟩
  choose f hf using obtainV
  have diff {A B : Finset (H C)} (ha : A ⊆ F) (hb : B ⊆ F) :
      cuts M x (f A) \ cuts M x (f B) = A \ B := by
    rw [hf,hf,inter_eq_left.mpr ha, inter_eq_left.mpr hb]
    ext k
    simp only [mem_sdiff,mem_union]
    have h : k ∈ A → k ∉ P := fun e => dis k (ha e)
    tauto
  apply hD C (H C) F f
  intro A ha B hb
  rw [hamm M x,diff ha hb,diff hb ha]
  congr 2 <;> ext <;> simp

end IUMedian
