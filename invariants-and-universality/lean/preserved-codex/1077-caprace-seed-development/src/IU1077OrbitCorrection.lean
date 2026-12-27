import IU1077LiftPhases
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

variable {x : E}

/-- There is exactly one translate on which the a-vertex has phase zero. -/
theorem unique_zero (h : IsOfFinOrder x) (hs : x ∈ Seed) (g : E) :
    ∃ j ∈ Finset.range (orderOf x), clock h .a (x^j*g) = 0 ∧
      ∀ k ∈ Finset.range (orderOf x), clock h .a (x^k*g) = 0 → k = j := by
  let _ : NeZero (orderOf x) := ⟨h.orderOf_pos.ne'⟩
  refine ⟨(-clock h .a g).val,Finset.mem_range.mpr (ZMod.val_lt _),?_,?_⟩
  · rw [ticks h hs,ZMod.natCast_zmod_val,add_neg_cancel]
  intro k hk he
  rw [ticks h hs] at he
  rw [← eq_neg_of_add_eq_zero_right he,ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]

theorem periodic_curl {c : Form} (hc : Periodic x c) (g i) (n : ℕ) :
    curl c (x^n*g,i) = curl c (g,i) := by
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (show curl c (x*(x^n*g),i) = curl c (x^n*g,i) by simp only [curl,hc _ _]).trans ih

/-- An invariant integral face assignment on a finite set lifts to
an invariant cochain. Solve on the entire finite union of translates,
putting the assigned value at a single marked translate, then add
all translates. No division of cochains is used. -/
theorem lift_periodic_curl (h : IsOfFinOrder x) (hs : x ∈ Seed) (F : Tiles)
    (f : Tile → ℤ) (hf : ∀ g i (n : ℕ), f (x^n*g,i) = f (g,i)) :
    ∃ d, Periodic x d ∧ ∀ t ∈ F, curl d t = f t := by
  let K := F.biUnion (fun t => (Finset.range (orderOf x)).image (fun j => (x^j*t.1,t.2)))
  let b : Tile → ℤ := fun t => if clock h .a t.1 = 0 then f t else 0
  obtain ⟨c,hc⟩ := realize_curl b K
  refine ⟨total x c,total_periodic _ _,?_⟩
  rintro ⟨g,i⟩ hi
  obtain ⟨j,hj,he,hu⟩ := unique_zero h hs g
  have hm (k) (hk : k ∈ Finset.range (orderOf x)) :
      curl c (x^k*g,i) = if clock h .a (x^k*g) = 0 then f (g,i) else 0 := by
    have ht : (x^k*g,i) ∈ K :=
      Finset.mem_biUnion.mpr ⟨(g,i),hi,Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
    rw [hc _ ht]
    simp only [b,hf]
  rw [total_curl,Finset.sum_eq_single_of_mem j hj,hm _ hj,ite_eq_left he]
  intro k hk hn
  rw [hm k hk,ite_eq_right (fun ha => hn (hu k hk ha))]

theorem closed_lift (h : IsOfFinOrder x) (hs : x ∈ Seed) (F : Tiles) :
    ∃ c, Tracks h c ∧ Periodic x c ∧ ∀ t ∈ F, curl c t = 0 := by
  obtain ⟨c,ht,hc⟩ := periodic_lift h hs
  let n : ℤ := orderOf x
  let f (t : Tile) := curl c t / n
  obtain ⟨d,hd,hf⟩ := lift_periodic_curl h hs F f
    (fun g i k => by simp only [f,periodic_curl hc])
  refine ⟨fun p => c p - n*d p,?_,?_,?_⟩
  · intro e g
    simp only [n,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,sub_zero,ht _ _]
  · intro e g
    simp only [hc _ _,hd _ _]
  intro t he
  have hw : n * curl d t = curl c t := by
    rw [hf t he]; exact Int.mul_ediv_cancel' (ht.multiple t)
  simp only [curl] at hw ⊢
  linear_combination -hw
end Straight

end
end IU1077.Cap.Development
