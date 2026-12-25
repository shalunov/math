import WAlgebraDefs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
A common lower-bound argument for both products. We use the exact generating
family, allowing an arbitrary set of indices in each fibre of the block map.
The proof only needs single-block deletions. In particular it does not
assume that the quotient has a basis of deletable vectors.
-/

universe u v
namespace Width
open Cardinal
open scoped Classical

variable {k : Type u} [Field k] {Q : Type v} [AddCommGroup Q] [Module k Q]
    {q : Q →ₗ[k] Q →ₗ[k] Q} {B J : Type v} {b : J → B} {g : J → Q}

/-- A generating family for the nonunital algebra or Lie algebra. -/
def AlgGenerates (q : Q →ₗ[k] Q →ₗ[k] Q) (g : J → Q) : Prop :=
  ∀ P : Q → Prop, P 0 → (∀ j, P (g j)) →
    (∀ x y, P x → P y → P (x + y)) →
    (∀ (r : k) x, P x → P (r • x)) →
    (∀ x y, P x → P y → P (q x y)) → ∀ x, P x

/-- Setting one *whole* block to zero and fixing the other generators
descends to an algebra endomorphism. -/
def BlockDeletes (q : Q →ₗ[k] Q →ₗ[k] Q) (g : J → Q) (b : J → B) : Prop :=
  ∀ i, ∃ d : Q →ₗ[k] Q, (∀ x y, d (q x y) = q (d x) (d y)) ∧
    (∀ j, b j = i → d (g j) = 0) ∧ (∀ j, b j ≠ i → d (g j) = g j)

/-- A two-step quotient with strictly small, possibly nonuniform, blocks. -/
def SmallBase (q : Q →ₗ[k] Q →ₗ[k] Q) (I : Type u) : Prop :=
  (∀ x y z, q (q x y) z = 0) ∧ (∀ x y z, q x (q y z) = 0) ∧
  ∃ (J B : Type v) (g : J → Q) (b : J → B),
    AlgGenerates q g ∧ BlockDeletes q g b ∧
    ∀ i, lift.{u} #{j | b j = i} < lift.{v} #I

namespace Block

/-- An endomorphism that retains a prescribed finite set of blocks and
acts by either identity or zero on each generator. -/
structure Cut (q : Q →ₗ[k] Q →ₗ[k] Q) (g : J → Q) (b : J → B)
    (T : Finset B) (d : Q →ₗ[k] Q) : Prop where
  prod : ∀ x y, d (q x y) = q (d x) (d y)
  keep : ∀ j, b j ∈ T → d (g j) = g j
  acts : ∀ j, d (g j) = g j ∨ d (g j) = 0

variable {T : Finset B} {d e : Q →ₗ[k] Q}

theorem cut_id : Cut q g b T LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl⟩

theorem Cut.comp (hd : Cut q g b T d) (he : Cut q g b T e) : Cut q g b T (d.comp e) := by
  refine ⟨fun x y => ?_, fun j hj => ?_, fun j => ?_⟩
  · simp only [LinearMap.comp_apply, he.prod, hd.prod]
  · simp only [LinearMap.comp_apply, he.keep j hj, hd.keep j hj]
  · rw [LinearMap.comp_apply]
    rcases he.acts j with hj | hj
    · rw [hj]
      exact hd.acts j
    · exact Or.inr (by rw [hj, map_zero])

theorem Cut.comm (hd : Cut q g b T d) (he : Cut q g b T e)
    (gen : AlgGenerates q g) : ∀ x, d (e x) = e (d x) := by
  refine gen (fun x => d (e x) = e (d x)) ?_ (fun j => ?_)
    (fun x y hx hy => ?_) (fun r x hx => ?_) (fun x y hx hy => ?_)
  · simp
  · rcases hd.acts j with h | h <;> rcases he.acts j with h' | h' <;> simp [h, h']
  · simp only [map_add, hx, hy]
  · simp only [map_smul, hx]
  · simp only [hd.prod, he.prod, hx, hy]

/-- Each element is fixed by every cut retaining its finite support. -/
theorem support (gen : AlgGenerates q g) (b : J → B) :
    ∀ x, ∃ T : Finset B, ∀ d, Cut q g b T d → d x = x := by
  have shrink {U V : Finset B} (h : U ⊆ V) {a} (ha : Cut q g b V a) : Cut q g b U a :=
    ⟨ha.prod, fun j hj => ha.keep j (h hj), ha.acts⟩
  refine gen (fun x => ∃ T : Finset B, ∀ d, Cut q g b T d → d x = x)
    ⟨∅, fun d _ => map_zero d⟩ (fun j => ⟨{b j}, fun _ hd => hd.keep j (by simp)⟩)
    (fun x y hx hy => ?_) (fun r x hx => ?_) (fun x y hx hy => ?_)
  · obtain ⟨U, hu⟩ := hx
    obtain ⟨V, hv⟩ := hy
    exact ⟨U ∪ V, fun a ha => by
      rw [map_add, hu a (shrink Finset.subset_union_left ha),
        hv a (shrink Finset.subset_union_right ha)]⟩
  · obtain ⟨U, hu⟩ := hx
    exact ⟨U, fun a ha => by rw [map_smul, hu a ha]⟩
  · obtain ⟨U, hu⟩ := hx
    obtain ⟨V, hv⟩ := hy
    exact ⟨U ∪ V, fun a ha => by
      rw [ha.prod, hu a (shrink Finset.subset_union_left ha),
        hv a (shrink Finset.subset_union_right ha)]⟩

/-- The span of the left translations of the retained generators. -/
def leftSpan (q : Q →ₗ[k] Q →ₗ[k] Q) (g : J → Q) (b : J → B) (T : Finset B) :=
  Submodule.span k (Set.range fun j : {j | b j ∈ T} => q (g j.val))

/-- Project a single element to the retained blocks. By finite induction on
its expression this needs only finitely many single-block deletions.
The left translation is in the prescribed span because products annihilate. -/
theorem project (nil : ∀ x y z, q (q x y) z = 0)
    (gen : AlgGenerates q g) (del : BlockDeletes q g b) (T : Finset B) :
    ∀ x, ∃ d, Cut q g b T d ∧ (∀ e, Cut q g b T e → e (d x) = d x) ∧
      q (d x) ∈ leftSpan q g b T := by
  let S := leftSpan q g b T
  have zero : q 0 ∈ S := by rw [map_zero]; exact S.zero_mem
  refine gen (fun x => ∃ d, Cut q g b T d ∧ (∀ e, Cut q g b T e → e (d x) = d x) ∧
    q (d x) ∈ S) ⟨LinearMap.id, cut_id, fun e _ => map_zero e, zero⟩ (fun j => ?_)
    (fun x y hx hy => ?_) (fun r x hx => ?_) (fun x y hx hy => ?_)
  · by_cases hj : b j ∈ T
    · exact ⟨LinearMap.id, cut_id, fun _ he => he.keep j hj,
        Submodule.subset_span (Set.mem_range_self (f := fun i : {j | b j ∈ T} => q (g i.val)) ⟨j,hj⟩)⟩
    obtain ⟨a, ap, az, ak⟩ := del (b j)
    refine ⟨a, ⟨ap, fun i hi => ak i (fun h => hj (h ▸ hi)), fun i => ?_⟩,
      fun e _ => by rw [az j rfl, map_zero], by rw [az j rfl]; exact zero⟩
    exact (eq_or_ne (b i) (b j)).elim (fun h => Or.inr (az i h)) (fun h => Or.inl (ak i h))
  · obtain ⟨a, ha, ax, sx⟩ := hx
    obtain ⟨c, hc, cy, sy⟩ := hy
    refine ⟨a.comp c, ha.comp hc, ?_⟩
    rw [LinearMap.comp_apply, map_add, map_add, ha.comm hc gen x, ax c hc, cy a ha]
    exact ⟨fun e he => by rw [map_add, ax e he, cy e he],
      by rw [map_add]; exact S.add_mem sx sy⟩
  · obtain ⟨a, ha, ax, sx⟩ := hx
    refine ⟨a, ha, ?_⟩
    rw [map_smul]
    exact ⟨fun e he => by rw [map_smul, ax e he], by rw [map_smul]; exact S.smul_mem r sx⟩
  · obtain ⟨a, ha, ax, _⟩ := hx
    obtain ⟨c, hc, cy, _⟩ := hy
    refine ⟨a.comp c, ha.comp hc, ?_⟩
    rw [LinearMap.comp_apply, hc.prod, ha.prod, ha.comm hc gen x, ax c hc, cy a ha]
    have hz : q (q (a x) (c y)) = 0 := LinearMap.ext (nil _ _)
    exact ⟨fun e he => by rw [he.prod, ax e he, cy e he], by rw [hz]; exact S.zero_mem⟩

end Block
end Width
