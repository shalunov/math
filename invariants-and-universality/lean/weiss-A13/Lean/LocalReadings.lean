module

public import LocalCuts

/-!
Local observations of components. On the free model we can use the
whole set of colors in a small component as the tag. This avoids
selecting a point of that component with a global ordering.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {G X P : Type*} [Group G] [Group P] [MulAction G X]
  {Y A : Set X} {E S : Set G} {d q : ℕ}

def flood (E : Set G) (Y A : Set X) : ℕ → Set X
  | 0 => Y ∩ A
  | n+1 => Y ∩ tube E (flood E Y A n)

theorem flood_inside (n : ℕ) : flood E Y A n ⊆ Y := by
  cases n <;> exact inter_subset_left

theorem flood_mono (he : Test E) : Monotone (flood E Y A) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact ⟨flood_inside n hx,he.sub_tube _ hx⟩

theorem flood_iff (he : Test E) (bound : Small E Y d) (x : X) :
    x ∈ flood E Y A d ↔ ∃ y ∈ Comp E Y x, y ∈ A := by
  constructor
  · clear bound
    induction d generalizing x with
    | zero => exact fun h => ⟨x,Reach.refl h.1,h.2⟩
    | succ d ih =>
      rintro ⟨hx,z,hz,e⟩
      obtain ⟨y,hy,hya⟩ := ih z hz
      exact ⟨y,((Reach.refl hx).tail (e.symm he) (flood_inside _ hz)).trans hy,hya⟩
  rintro ⟨y,hy,ya⟩
  change Reach E Y x y at hy
  by_contra miss
  let B (n) := Comp E Y x ∩ flood E Y A n
  have sub (n) : B n ⊆ Comp E Y x := inter_subset_left
  have fin (n) := (bound x).1.subset (sub n)
  have seed (n) : y ∈ B n := ⟨hy,flood_mono he (Nat.zero_le n) ⟨hy.right,ya⟩⟩
  have strict (n) (lt : n < d) : B n ⊂ B (n+1) := by
    refine ⟨fun _ h => ⟨h.1,flood_mono he (Nat.le_succ n) h.2⟩,?_⟩
    intro reverse
    apply miss
    have hx := (hy.symm he).propagate (P := fun z => z ∈ B n) (seed n)
      (fun a b _ ha e hb => reverse ⟨Reach.tail ha.1 e hb,hb,a,ha.2,e⟩)
    exact flood_mono he lt.le hx.2
  have grow (n) (hn : n ≤ d) : n < (B n).ncard := by
    induction n with
    | zero => exact (ncard_pos (fin _)).mpr ⟨_,seed _⟩
    | succ n ih => exact lt_of_le_of_lt (ih (by omega)) (ncard_lt_ncard (strict n hn) (fin _))
  exact (not_lt_of_ge (((bound x).sub (sub d)).2)) (grow d le_rfl)

theorem sameComp (he : Test E) {x y : X} (h : Reach E Y x y) :
    Comp E Y x = Comp E Y y :=
  Set.ext (fun _ => ⟨fun p => (h.symm he).trans p,fun p => h.trans p⟩)

namespace Locality

variable (L : Locality G X)

theorem rem {W : Fin q → Set X} (m : ∀ j, L.good (W j)) : L.good (remaining univ W) := by
  have u := L.any (p := fun j x => x ∈ W j) m
  convert L.diff L.full u using 1
  ext x
  simp [remaining]

theorem floodLocal (he : E.Finite) (my : L.good Y) (ma : L.good A) (n : ℕ) :
    L.good (flood E Y A n) := by
  induction n with
  | zero => exact L.both my ma
  | succ n ih => exact L.both my (L.nearby he ih)

theorem componentTags {I : Type*} [Finite I] {f : X → I} (he : Test E)
    (bound : Small E Y d) (my : L.good Y) (mf : L.Fib f) (r : G) :
    L.Fib (fun x => f '' Comp E Y (r • x)) := by
  apply L.setValues
  intro i
  convert L.move r (L.floodLocal he.fin my (mf i) d) using 1
  ext x
  exact (flood_iff he bound (r • x)).symm

theorem read {C : P → Type} [∀ h, Finite (C h)] {U : Set P} {k : ℕ}
    (R : Rule U C k) {w : X → Tape C} (m : ∀ h r, L.Fib (fun x => w x h r)) :
    L.Fib (fun x => R.read (w x)) := by
  let : Finite R.I := R.tags.to_subtype
  let : Finite R.F := R.readFin.to_subtype
  let code (x : X) (h : R.I) (r : R.F) := w x h.val r.val
  have mc : L.Fib code := by
    apply L.bundle (f := fun (h : R.I) x (r : R.F) => w x h.val r.val)
    intro h
    exact L.bundle (f := fun (r : R.F) x => w x h.val r.val) (fun r => m _ _)
  exact L.tabulate mc (fun _ _ e =>
    R.same _ _ fun h hh r hr => congrFun (congrFun e ⟨h,hh⟩) ⟨r,hr⟩)

def Cover (S : Set G) (k : ℕ) :=
  ∃ d : ℕ, ∃ A : Fin k → Set X,
    (∀ j, L.good (A j) ∧ Small S (A j) d) ∧ ∀ x, ∃ j, x ∈ A j

theorem coverSum {k : ℕ} {D : Set G} {W : Fin q → Set X} {f : X → Fin k}
    (cut : ∀ j, L.good (W j) ∧ Small S (W j) d) (my : L.good Y)
    (inc : remaining univ W ⊆ Y) (mf : L.Fib f) (fd : D.Finite)
    (vis : ∀ i, Visible D (Reach S {x | x ∈ Y ∧ f x = i})) :
    L.Cover S (q+k) := by
  let B (i) := {x | x ∈ Y ∧ f x = i}
  let V : Fin q ⊕ Fin k → Set X := Sum.elim W B
  let e : Fin q ⊕ Fin k ≃ Fin (q+k) := finSumFinEquiv
  refine ⟨max d D.ncard,fun i => V (e.symm i),?_,?_⟩
  · intro i
    dsimp only
    cases e.symm i with
    | inl j => exact ⟨(cut j).1,(cut j).2.weaken (le_max_left _ _)⟩
    | inr j =>
      refine ⟨L.both my (mf j),?_⟩
      intro x
      exact ((ball_bound fd x).weaken (le_max_right _ _)).sub
        (fun _ h => ⟨x,rfl,vis j h⟩)
  intro x
  by_cases hit : ∃ j, x ∈ W j
  · obtain ⟨j,hj⟩ := hit
    refine ⟨e (.inl j),?_⟩
    simp only [e.symm_apply_apply]
    exact hj
  refine ⟨e (.inr (f x)),?_⟩
  simp only [e.symm_apply_apply]
  exact ⟨inc (remaining_iff.mpr ⟨mem_univ x,not_exists.mp hit⟩),rfl⟩

end Locality
end Weiss.Window
end
end
