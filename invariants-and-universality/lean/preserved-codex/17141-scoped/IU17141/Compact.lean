import IU17141.Common
import Mathlib.Basic.Countable.Basic
import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice

/-! Compactness for rooted ordinary embeddings and the passage to all components.
The finite choices for a vertex are the host ball up to its distance from the
root. Rado selection implements compactness on these finite sets. -/

namespace PlanarHost
open SimpleGraph

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {Δ D : ℕ}

/-- Closed graph balls, grown one step at a time. -/
def layers (G : SimpleGraph V) (r : V) : ℕ → Set V
  | 0 => {r}
  | n + 1 => layers G r n ∪ ⋃ x ∈ layers G r n, G.neighborSet x

theorem layers_mono (G : SimpleGraph V) (r : V) : Monotone (layers G r) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem layers_root (G : SimpleGraph V) (r : V) (n : ℕ) : r ∈ layers G r n :=
  layers_mono G r (Nat.zero_le n) (show r ∈ layers G r 0 from rfl)

theorem layers_step {r x y : V} {n : ℕ} (hx : x ∈ layers G r n) (h : G.Adj x y) :
    y ∈ layers G r (n + 1) :=
  Or.inr (Set.mem_biUnion hx h)

theorem layers_finite (hg : Bounded G Δ) (r : V) (n : ℕ) : (layers G r n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton r
  | succ n ih =>
    refine ih.union (ih.biUnion fun x _ => ?_)
    obtain ⟨s, hs, _⟩ := hg x
    exact s.finite_toSet.subset (fun y hy => (hs y).mpr hy)

theorem layers_exhaust {r x : V} (h : G.Reachable r x) : ∃ n, x ∈ layers G r n := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, layers_step hn h⟩

theorem layers_connected (G : SimpleGraph V) (r : V) (N : ℕ) :
    (G.induce (layers G r N)).Connected := by
  let s := layers G r N
  let root : s := ⟨r, layers_root G r N⟩
  have aux (n : ℕ) (hn : n ≤ N) (x : s) (hx : x.val ∈ layers G r n) :
      (G.induce s).Reachable root x := by
    induction n generalizing x with
    | zero =>
      have hxr : x = root := Subtype.ext hx
      rw [hxr]
    | succ n ih =>
      have hn' := Nat.le_of_succ_le hn
      rcases hx with hx | hx
      · exact ih hn' x hx
      obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp hx
      let y' : s := ⟨y, layers_mono G r hn' hy⟩
      have h' : (G.induce s).Adj y' x := h
      exact (ih hn' y' hy).trans h'.reachable
  exact (connected_iff_exists_forall_reachable _).mpr ⟨root, fun x => aux N le_rfl x x.property⟩

/-- Edge preservation inside a larger induced ball bounds each image by
the vertex's own radius. -/
theorem layers_image {r : V} {N : ℕ} (f : layers G r N → W)
    (hf : ∀ x y, (G.induce (layers G r N)).Adj x y → H.Adj (f x) (f y))
    (n : ℕ) (hn : n ≤ N) (x : layers G r N) (hx : x.val ∈ layers G r n) :
    f x ∈ layers H (f ⟨r, layers_root G r N⟩) n := by
  induction n generalizing x with
  | zero =>
    have hxr : x = ⟨r, layers_root G r N⟩ := Subtype.ext hx
    rw [hxr]
    exact layers_root _ _ _
  | succ n ih =>
    have hn' := Nat.le_of_succ_le hn
    rcases hx with hx | hx
    · exact layers_mono _ _ (Nat.le_succ n) (ih hn' x hx)
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp hx
    let y' : layers G r N := ⟨y, layers_mono G r hn' hy⟩
    exact layers_step (ih hn' y' hy) (hf y' x h)

/-- Each component admits a rooted embedding if all of its finite induced
balls do. There is no countability restriction in this compactness step. -/
theorem compactComponent (hh : Bounded H D) (o : W)
    (c : G.ConnectedComponent) (r : c.supp)
    (small : ∀ (n : ℕ), ∃ f : layers G r.val n ↪ W, f ⟨r, layers_root G r n⟩ = o ∧
      ∀ x y, (G.induce (layers G r.val n)).Adj x y → H.Adj (f x) (f y)) :
    ∃ f : c.supp ↪ W, f r = o ∧
      ∀ x y, (G.induce c.supp).Adj x y → H.Adj (f x) (f y) := by
  classical
  choose f hroot hf using small
  choose radius hr using fun x : c.supp =>
    layers_exhaust (c.reachable_of_mem_supp r.property x.property)
  let B (x : c.supp) := ↥(layers H o (radius x))
  have instB (x : c.supp) : Finite (B x) := layers_finite hh o (radius x)
  let incl (s : Finset c.supp) (x : s) : layers G r.val (s.sup radius) :=
    ⟨x.val.val, layers_mono G r (Finset.le_sup x.property) (hr x.val)⟩
  let g (s : Finset c.supp) (x : s) : B x.val :=
    ⟨f (s.sup radius) (incl s x), by
      have h := layers_image (f (s.sup radius)) (hf _) (radius x.val)
        (Finset.le_sup x.property) (incl s x) (hr x.val)
      rw [hroot] at h
      exact h⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := B) g
  let F (x : c.supp) : W := (χ x).val
  have paired (x y : c.supp) :
      ∃ (n : ℕ) (hx : x.val ∈ layers G r.val n) (hy : y.val ∈ layers G r.val n),
        F x = f n ⟨x.val, hx⟩ ∧ F y = f n ⟨y.val, hy⟩ := by
    obtain ⟨t, hst, ht⟩ := hχ {x, y}
    let x' : ↥({x, y} : Finset c.supp) := ⟨x, by simp⟩
    let y' : ↥({x, y} : Finset c.supp) := ⟨y, by simp⟩
    exact ⟨t.sup radius, (incl t (Set.inclusion hst x')).property,
      (incl t (Set.inclusion hst y')).property,
      congrArg Subtype.val (ht x'), congrArg Subtype.val (ht y')⟩
  have hinj : Function.Injective F := by
    intro x y h
    obtain ⟨n, hx, hy, ex, ey⟩ := paired x y
    rw [ex, ey] at h
    have he := congrArg Subtype.val ((f n).injective h)
    exact Subtype.ext he
  refine ⟨⟨F, hinj⟩, ?_, ?_⟩
  · obtain ⟨n, _, _, e, _⟩ := paired r r
    exact e.trans (hroot n)
  · intro x y h
    change H.Adj (F x) (F y)
    obtain ⟨n, hx, hy, ex, ey⟩ := paired x y
    rw [ex, ey]
    exact hf n _ _ h

/-- Pairwise disjoint copies indexed by the natural numbers. -/
def copies (H : SimpleGraph W) : SimpleGraph (ℕ × W) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => H.irrefl h.2⟩

theorem copiesBound (h : Bounded H D) : Bounded (copies H) D := by
  classical
  rintro ⟨n, x⟩
  obtain ⟨s, hs, hD⟩ := h x
  refine ⟨s.image (Prod.mk n), ?_, Finset.card_image_le.trans hD⟩
  rintro ⟨m, y⟩
  rw [Finset.mem_image]
  change (∃ a ∈ s, (n, a) = (m, y)) ↔ n = m ∧ H.Adj x y
  constructor
  · rintro ⟨a, ha, e⟩
    cases e
    exact ⟨rfl, (hs _).mp ha⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, (hs y).mpr hy, rfl⟩


/-- Arbitrary countable unions of embeddable connected components embed into
the same fixed countable family of copies. The empty guest is allowed. -/
theorem ordinary_of_components [Countable V]
    (emb : ∀ c : G.ConnectedComponent, Ordinary (G.induce c.supp) H) :
    Ordinary G (copies H) := by
  classical
  have hsurj : Function.Surjective G.connectedComponentMk :=
    fun c => c.nonempty_supp
  let : Countable G.ConnectedComponent := hsurj.countable
  obtain ⟨idx⟩ := nonempty_embedding_nat G.ConnectedComponent
  unfold Ordinary at emb
  choose f hf using emb
  let F (x : V) := f (G.connectedComponentMk x) ⟨x, rfl⟩
  have read (c : G.ConnectedComponent) (x : V) (h : G.connectedComponentMk x = c) :
      F x = f c ⟨x, h⟩ := by
    subst c
    rfl
  let phi (x : V) := (idx (G.connectedComponentMk x), F x)
  have hinj : Function.Injective phi := by
    intro x y h
    have he := idx.injective (congrArg Prod.fst h)
    have hF : F x = F y := congrArg Prod.snd h
    rw [read _ x he, read _ y rfl] at hF
    exact congrArg Subtype.val ((f _).injective hF)
  refine ⟨⟨phi, hinj⟩, ?_⟩
  intro x y h
  have he := ConnectedComponent.connectedComponentMk_eq_of_adj h
  refine ⟨congrArg idx he, ?_⟩
  change H.Adj (F x) (F y)
  rw [read _ x he, read _ y rfl]
  exact hf _ _ _ h

/-- It suffices to embed every finite connected induced subgraph with any
prescribed root sent to a single fixed host vertex. -/
theorem compactHost [Countable V] (hg : Bounded G Δ) (hh : Bounded H D) (o : W)
    (small : ∀ (s : Set V) [Finite s], (G.induce s).Connected → ∀ r : s,
      ∃ f : s ↪ W, f r = o ∧ ∀ x y, (G.induce s).Adj x y → H.Adj (f x) (f y)) :
    Ordinary G (copies H) := by
  apply ordinary_of_components
  intro c
  obtain ⟨r, hr⟩ := c.nonempty_supp
  have localEmb (n : ℕ) := by
    let : Finite (layers G r n) := layers_finite hg r n
    exact small _ (layers_connected G r n) ⟨r, layers_root G r n⟩
  obtain ⟨f, _, hf⟩ := compactComponent hh o c ⟨r, hr⟩ localEmb
  exact ⟨f, hf⟩

end PlanarHost
