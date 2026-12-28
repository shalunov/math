import IUSides
/-!
A finite interval represented by its separating cuts. No local finiteness
is needed. This construction also realizes the Hamming cubes used to
test the degree and dimension hypotheses separately.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
variable {C : G.ConnectedComponent}

variable (M : Median G)
include M

theorem med_cuts (x u v : V C) :
    cuts M x (medianOp M x u v) = cuts M x u ∩ cuts M x v := by
  ext h
  simp only [mem_inter,cut_iff]
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨⟨hx,fun h₁ => hn (majority M h _ _ _ (.inl ⟨hx,h₁⟩))⟩,
      hx,fun h₂ => hn (majority M h _ _ _ (.inr (.inl ⟨hx,h₂⟩)))⟩
  · rintro ⟨⟨hx,hu⟩,_,hv⟩
    exact ⟨hx,majority M (bar h) _ _ _ (.inr (.inr ⟨hu,hv⟩))⟩

theorem hamm (x u v : V C) :
    d u v = (cuts M x u \ cuts M x v).card + (cuts M x v \ cuts M x u).card := by
  have ht : MedianAt x u v (medianOp M x u v) := (M C x u v).choose_spec.1
  have h₁ := card_sdiff_add_card_inter (cuts M x u) (cuts M x v)
  have h₂ := card_sdiff_add_card_inter (cuts M x v) (cuts M x u)
  rw [inter_comm] at h₂
  rw [← med_cuts, cut_card,cut_card] at h₁ h₂
  have h₃ := sym (medianOp M x u v) u
  unfold MedianAt Bt at ht
  omega

theorem cuts_inj (x : V C) : Function.Injective (cuts M x) := by
  intro u v e
  apply d_zero.mp
  rw [hamm M x, e]
  simp

/-- Realize any lower set in the interval. -/
theorem interval (x y : V C) (A : Finset (H C)) (hA : A ⊆ cuts M x y)
    (down : ∀ h ∈ A, ∀ k ∈ cuts M x y, k ≤ h → k ∈ A) :
    ∃ z, cuts M x z = A := by
  let J := cuts M x y
  let P : Set (V C) := {z | ∀ h : H C, x ∈ h.val → y ∈ h.val → z ∈ h.val}
  have hx : x ∈ P := fun _ a _ => a
  have hy : y ∈ P := fun _ _ b => b
  have st : Stable (medianOp M) P := by
    intro u v w hu h a b
    apply majority M h
    rcases hu with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact .inl ⟨e h a b,f h a b⟩
    · exact .inr (.inl ⟨e h a b,f h a b⟩)
    · exact .inr (.inr ⟨e h a b,f h a b⟩)
  let T (h : H C) := if h ∈ A then bar h else h
  have meet (h : H C) (hh : h ∈ J) : ∃ z, z ∈ P ∧ z ∈ (T h).val := by
    obtain ⟨a,b⟩ := (cut_iff M).mp hh
    by_cases q : h ∈ A
    · exact ⟨y,hy,by simpa [T,q] using b⟩
    · exact ⟨x,hx,by simpa [T,q] using a⟩
  have both (h : H C) (hh : h ∈ J) (k : H C) (hk : k ∈ J) :
      ∃ z, z ∈ (T h).val ∧ z ∈ (T k).val := by
    obtain ⟨a,b⟩ := (cut_iff M).mp hh
    obtain ⟨c,e⟩ := (cut_iff M).mp hk
    by_cases q : h ∈ A <;> by_cases s : k ∈ A
    · exact ⟨y,by simp [T,q,b], by simp [T,s,e]⟩
    · have hn : ¬ k.val ⊆ h.val := fun l => s (down h q k hk l)
      obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hn
      exact ⟨z,by simp [T,q,hz'],by simp [T,s,hz]⟩
    · have hn : ¬ h.val ⊆ k.val := fun l => q (down k s h hh l)
      obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hn
      exact ⟨z,by simp [T,q,hz],by simp [T,s,hz']⟩
    · exact ⟨x,by simp [T,q,a], by simp [T,s,c]⟩
  let E := insert P (J.image (fun h => (T h).val))
  have stable : ∀ S ∈ E, Stable (medianOp M) S := by
    intro S hS
    rcases mem_insert.mp hS with rfl|hS
    · exact st
    obtain ⟨h,_,rfl⟩ := mem_image.mp hS
    exact majority M (T h)
  have meets : ∀ S ∈ E, ∀ U ∈ E, ∃ z, z ∈ S ∧ z ∈ U := by
    intro S hS U hU
    rcases mem_insert.mp hS with rfl|hS <;> rcases mem_insert.mp hU with rfl|hU
    · exact ⟨x,hx,hx⟩
    · obtain ⟨h,hh,rfl⟩ := mem_image.mp hU
      exact meet h hh
    · obtain ⟨h,hh,rfl⟩ := mem_image.mp hS
      obtain ⟨z,ha,hb⟩ := meet h hh
      exact ⟨z,hb,ha⟩
    · obtain ⟨h,hh,rfl⟩ := mem_image.mp hS
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hU
      exact both h hh k hk
  obtain ⟨z,hz⟩ := median_helly (medianOp M) x E id stable meets
  have hzp : z ∈ P := hz P (mem_insert_self _ _)
  refine ⟨z,?_⟩
  ext h
  rw [cut_iff]
  by_cases hh : h ∈ J
  · have hz' : z ∈ (T h).val := hz _ (mem_insert_of_mem
      (mem_image_of_mem (fun k => (T k).val) hh))
    by_cases t : h ∈ A
    · have hn : z ∉ h.val := by simpa [T,t] using hz'
      exact iff_of_true ⟨((cut_iff M).mp hh).1, hn⟩ t
    · have hn : z ∈ h.val := by simpa [T,t] using hz'
      exact iff_of_false (fun hq => hq.2 hn) t
  · refine iff_of_false ?_ (fun ha => hh (hA ha))
    exact fun hq => hh ((cut_iff M).mpr ⟨hq.1,fun hy' => hq.2 (hzp h hq.1 hy')⟩)

end IUMedian
