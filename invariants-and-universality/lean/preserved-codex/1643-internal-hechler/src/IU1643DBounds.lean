import IU1643DSlots

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book}

def ranks (f : Guest D) (x : A) : RealName D := by
  let r (n : ℕ) (p : P) (m : ℕ) := ∃ y, f.val (n,x) p y ∧ level y = m
  refine ⟨r,⟨?_,?_,?_⟩⟩
  · intro p n
    obtain ⟨q,y,e,d⟩ := f.property.1 p (n,x)
    exact ⟨q,_,e,y,d,rfl⟩
  · rintro n p m k ⟨y,u,rfl⟩ ⟨z,v,rfl⟩
    exact congrArg level (f.property.2.1 _ _ _ _ u v)
  · rintro n p q m ⟨y,u,rfl⟩ h
    exact ⟨y,f.property.2.2 _ _ _ _ u h,rfl⟩

theorem initial_bound (f : Guest D) (x : A) (p : P) (s : Finset ℕ) :
    ∃ q t, Ext D ⊤ q p ∧
      ∀ n ∈ s, ∃ y, f.val (n,x) q y ∧ level y ≤ t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,0,refl ..,by simp⟩
  | @insert n s _ ih =>
    obtain ⟨q,t,e,v⟩ := ih
    obtain ⟨r,y,u,w⟩ := f.property.1 q (n,x)
    refine ⟨r,max t (level y),trans u e,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨y,w,le_max_right ..⟩
    obtain ⟨z,a,b⟩ := v k h
    exact ⟨z,f.property.2.2 _ _ _ _ a u,b.trans (le_max_left ..)⟩

def Stable (f : Guest D) (i : I) (x : A) (p : P) (t : ℕ) : Prop :=
  ∀ q, Ext D ⊤ q p → ∀ n m y, Digit i n q m → f.val (n,x) q y →
    level y ≤ m ∨ level y ≤ t

theorem stable_dense {f : Guest D} {i : I} {x : A} (d : Dominates D i (ranks f x)) (p : P) :
    ∃ q t, Ext D ⊤ q p ∧ Stable f i x q t := by
  obtain ⟨s,e,k,h⟩ := d p
  obtain ⟨q,t,u,v⟩ := initial_bound f x s (Finset.range k)
  refine ⟨q,t,trans u e,?_⟩
  intro r hr n m y a b
  rcases lt_or_ge n k with small | large
  · obtain ⟨z,hz,w⟩ := v n (Finset.mem_range.mpr small)
    have eq := f.property.2.1 _ _ _ _ b (f.property.2.2 _ _ _ _ hz hr)
    exact Or.inr (eq.symm ▸ w)
  · obtain ⟨l,⟨z,hz,rfl⟩,w⟩ := h n large r (trans hr u) m a
    have eq := f.property.2.1 _ _ _ _ b hz
    exact Or.inl (eq.symm ▸ w)

theorem two_bounds (onto : Function.Surjective D) (f : Guest D) :
    ∃ i : I, ∃ c : Fn D A ℕ, ∀ x p t, c.val x p t → Stable f i x p t := by
  obtain ⟨i,_,d⟩ := forces_large_b onto (X := A) (label_card _).le (ranks f)
  refine ⟨i,resolve D (Stable f i) 0,?_⟩
  intro x p t h
  rcases resolved h with ⟨s,e,v⟩|no
  · exact fun q hq => v q (trans hq e)
  · obtain ⟨q,l,u,w⟩ := stable_dense (d x) p
    exact False.elim (no q u l ⟨q,refl ..,w⟩)

end
end InvariantsUniversality.FixedMoving.Decoder
