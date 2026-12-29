import RR.Walsh
open Finset MeasureTheory
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open RR.Generators
namespace RR.Fourier
noncomputable section
variable {n : ℕ}

def head (side : Bool) (k : ℕ) :=
  if side then k.unpair.2.unpair.1 else k.unpair.1.unpair.1

theorem ascend (side : Bool) (s : Letter n) (k : ℕ) (h : head side k ≠ col (inv s)) :
    k < index side s k ∧ head side (index side s k) = col s := by
  cases side
  · obtain ⟨l,r⟩ := up (n:=k.unpair.1) (col_bound (inv s)) (col_bound s) h
    have q := Nat.pair_lt_pair_left k.unpair.2 l
    rw [Nat.pair_unpair] at q
    exact ⟨q,by simp [head,index,roll,r]⟩
  obtain ⟨l,r⟩ := up (n:=k.unpair.2) (col_bound (inv s)) (col_bound s) h
  have q := Nat.pair_lt_pair_right k.unpair.1 l
  rw [Nat.pair_unpair] at q
  exact ⟨q,by simp [head,index,roll,r]⟩

theorem land {side : Bool} {s : Letter n} {k : ℕ} (h : k < index side s k) :
    head side (index side s k) = col s := by
  by_contra d
  have t := (ascend side (inv s) (index side s k) (by rwa [inv_inv])).1
  rw [index_inv] at t
  exact h.not_ge t.le

def route (side : Bool) (s : Letter n) (A : Finset ℕ) := A.image (index side s)
theorem index_inj (side : Bool) (s : Letter n) : Function.Injective (index side s) :=
  Function.LeftInverse.injective (index_inv side s)
theorem route_inj (side : Bool) (s : Letter n) : Function.Injective (route side s) :=
  Finset.image_injective (index_inj side s)

theorem compose (side : Bool) (s : Letter n) (A : Finset ℕ) (x : Tape) :
    char A (action side s x) = char (route side s A) x := by
  rw [char,char,route,prod_image (index_inj _ _).injOn]
  rfl

def good (side : Bool) (s : Letter n) (A : Finset ℕ) := head side (A.sup id) ≠ col (inv s)

theorem unique_bad {side : Bool} {s t : Letter n} {A : Finset ℕ}
    (h : ¬ good side s A) (g : ¬ good side t A) : s = t := by
  unfold good at h g
  have u := col_inj ((not_not.mp h).symm.trans (not_not.mp g))
  simpa only [inv_inv] using congrArg inv u

theorem code_eq {side : Bool} {s t : Letter n} {A B : Finset ℕ}
    (ha : A.Nonempty) (h : good side s A)
    (l : B.sup id ≤ A.sup id) (e : route side s A = route side t B) : s = t := by
  obtain ⟨a,u,r⟩ := exists_mem_eq_sup A ha id
  have w : A.sup id ∈ A := by rwa [r]
  have k : index side s (A.sup id) ∈ route side t B :=
    e ▸ (show index side s (A.sup id) ∈ route side s A from mem_image_of_mem _ w)
  obtain ⟨i,b,f⟩ := mem_image.mp k
  have p := ascend side s (A.sup id) h
  have g : i < index side t i := by
    rw [f]
    exact lt_of_le_of_lt ((le_sup (f:=id) b).trans l) p.1
  apply col_inj
  rw [← p.2,← land g,f]

theorem route_good (side : Bool) (D : Finset (Finset ℕ)) (z : ∀ A ∈ D, A.Nonempty) :
    Set.InjOn (fun p : Letter n × Finset ℕ => route side p.1 p.2)
      ↑((univ ×ˢ D).filter fun p : Letter n × Finset ℕ => good side p.1 p.2) := by
  rintro ⟨s,A⟩ u ⟨t,B⟩ v e
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨c,d⟩ := mem_filter.mp v
  have eq : s = t := by
    rcases le_total (B.sup id) (A.sup id) with h|h
    · exact code_eq (z _ (mem_product.mp a).2) b h e
    exact (code_eq (z _ (mem_product.mp c).2) d h e.symm).symm
  subst t
  exact Prod.ext rfl (route_inj side s e)

end
end RR.Fourier
