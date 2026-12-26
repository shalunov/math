import IUGHSlice

/-! A copy closed under neighbors preserves the entire chain relation
in both directions, using the distance of each underlying graph. -/
namespace IUA11
open GH Set
variable {X Y : Type}

private structure ClosedCopy (G : SimpleGraph X) (H : SimpleGraph Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  map : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y)
  lift : ∀ {x z}, H.Adj (f x) z → ∃ y, G.Adj x y ∧ f y = z

namespace ClosedCopy
variable {G : SimpleGraph X} {H : SimpleGraph Y} {f : X → Y} (h : ClosedCopy G H f)
include h

private theorem near {r : ℕ} {x y : X} (d : Near G r x y) : Near H r (f x) (f y) := by
  induction r generalizing x with
  | zero => simp only [Near] at *; simpa using congrArg f (show x = y by simpa using d)
  | succ r ih =>
    rw [near_succ] at *
    rcases d with rfl|⟨z,e,n⟩
    · exact .inl rfl
    exact .inr ⟨f z,h.map e,ih n⟩

private theorem up {r : ℕ} {x : X} {z : Y} (d : Near H r (f x) z) :
    ∃ y, Near G r x y ∧ f y = z := by
  induction r generalizing x with
  | zero => exact ⟨x,near_self _ _ _,by simpa [Near] using d⟩
  | succ r ih =>
    rcases near_succ.mp d with eq|⟨w,e,m⟩
    · exact ⟨x,near_self _ _ _,eq⟩
    obtain ⟨u,hu,rfl⟩ := h.lift e
    obtain ⟨y,hy,eq⟩ := ih m
    exact ⟨y,near_succ.mpr (.inr ⟨u,hu,hy⟩),eq⟩

private theorem down {r : ℕ} {x y : X} {S : Set Y}
    (p : F G r {v | f v ∈ S} x y) : F H r S (f x) (f y) := by
  induction p with
  | start hx => exact .start hx
  | step _ d hy ih => exact ih.step (h.near d) hy

private theorem liftF {r : ℕ} {x : X} {z : Y} {S : Set Y}
    (p : F H r S (f x) z) : ∃ y, F G r {v | f v ∈ S} x y ∧ f y = z := by
  induction p with
  | start hx => exact ⟨x,.start hx,rfl⟩
  | step _ d hy ih =>
    obtain ⟨w,q,rfl⟩ := ih
    obtain ⟨y,m,rfl⟩ := h.up d
    exact ⟨y,q.step m hy,rfl⟩

private theorem finite_iff (x : X) (r : ℕ) (S : Set Y) :
    {z | F H r S (f x) z}.Finite ↔ {y | F G r {v | f v ∈ S} x y}.Finite := by
  constructor
  · exact fun hs => (hs.preimage h.inj.injOn).subset fun _ p => h.down p
  · exact fun hs => (hs.image f).subset fun _ p => h.liftF p

end ClosedCopy

private theorem inducedCopy (G : SimpleGraph X) (B : Set X) :
    ClosedCopy (G.induce B) (slice G B) Subtype.val := by
  refine ⟨Subtype.val_injective,fun {x y} h => ⟨x.2,y.2,h⟩,?_⟩
  intro x z h
  exact ⟨⟨z,h.2.1⟩,h.2.2,rfl⟩

theorem slice_chain (G : SimpleGraph X) (B : Set X) (r : ℕ) (S : Set X) (x y : B) :
    F (slice G B) r S x.val y.val ↔ F (G.induce B) r {v : B | v.val ∈ S} x y := by
  refine ⟨fun p => ?_,(inducedCopy G B).down⟩
  obtain ⟨w,h,he⟩ := (inducedCopy G B).liftF p
  exact Subtype.ext he ▸ h

theorem slice_fin (G : SimpleGraph X) (B : Set X) (r : ℕ) (S : Set X) :
    (∀ v, {w | F (slice G B) r S v w}.Finite) ↔
      ∀ v : B, {w | F (G.induce B) r {z : B | z.val ∈ S} v w}.Finite := by
  constructor
  · exact fun h v => ((inducedCopy G B).finite_iff v r S).mp (h v)
  intro h v
  by_cases hv : v ∈ B
  · exact ((inducedCopy G B).finite_iff ⟨v,hv⟩ r S).mpr (h _)
  apply (finite_singleton v).subset
  intro w p
  change F (slice G B) r S v w at p
  have e {u : X} (q : Near (slice G B) r v u) : u = v := by
    have := near_succ.mp (near_mono q (Nat.le_succ r))
    rcases this with t|⟨_,a,_⟩
    · exact t.symm
    exact (hv a.1).elim
  change w = v
  induction p with
  | start => rfl
  | step _ d _ ih => exact e (ih ▸ d)

section
variable [MeasurableSpace X] [MeasurableSpace Y]

private theorem unionCopy (G : SimpleGraph X) (e : Y ≃ᵐ Par × X) (C : Set (Par × X)) (t : Par) :
    ClosedCopy (slice G {x | (t,x) ∈ C}) (fibers G e C) (fun x => e.symm (t,x)) := by
  refine ⟨fun _ _ h => congrArg Prod.snd (e.symm.injective h),?_,?_⟩
  · intro x y h
    change _ = _ ∧ _ ∈ C ∧ _ ∈ C ∧ G.Adj _ _
    simp only [e.apply_symm_apply]
    exact ⟨True.intro,h.1,h.2.1,h.2.2⟩
  · intro x z h
    change (e (e.symm (t,x))).1 = (e z).1 ∧ e (e.symm (t,x)) ∈ C ∧ e z ∈ C ∧
      G.Adj (e (e.symm (t,x))).2 (e z).2 at h
    simp only [e.apply_symm_apply] at h
    refine ⟨(e z).2,⟨h.2.1,?_,h.2.2.2⟩,?_⟩
    · change (t,(e z).2) ∈ C
      rw [h.1]
      exact h.2.2.1
    rw [h.1,Prod.mk.eta,e.symm_apply_apply]

theorem fibers_chain (G : SimpleGraph X) (e : Y ≃ᵐ Par × X) (C : Set (Par × X))
    (r : ℕ) (S : Set Y) (t : Par) (x y : X) :
    F (fibers G e C) r S (e.symm (t,x)) (e.symm (t,y)) ↔
      F (slice G {z | (t,z) ∈ C}) r {z | e.symm (t,z) ∈ S} x y := by
  have h := unionCopy G e C t
  refine ⟨fun p => ?_,h.down⟩
  obtain ⟨w,k,he⟩ := h.liftF p
  have eq : w = y := h.inj he
  exact eq ▸ k

theorem fibers_fin (G : SimpleGraph X) (e : Y ≃ᵐ Par × X) (C : Set (Par × X))
    (r : ℕ) (S : Set Y) :
    (∀ v, {w | F (fibers G e C) r S v w}.Finite) ↔
      ∀ t x, {y | F (slice G {z | (t,z) ∈ C}) r {z | e.symm (t,z) ∈ S} x y}.Finite := by
  constructor
  · exact fun h t x => ((unionCopy G e C t).finite_iff x r S).mp (h _)
  intro h v
  obtain ⟨⟨t,x⟩,rfl⟩ := e.symm.surjective v
  exact ((unionCopy G e C t).finite_iff x r S).mpr (h t x)

end
end IUA11
