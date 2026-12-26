import Chords
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Choose

/-! A longest path through each vertex covers its entire component.
The argument makes no finiteness assumption on the host graph. -/

open SimpleGraph

namespace CofiniteChain

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {v : V}

private def Steps (G : SimpleGraph V) (f : Fin (k + 1) → V) : Prop :=
  ∀ ⦃i j : Fin (k + 1)⦄, i.val + 1 = j.val → G.Adj (f i) (f j)

private def Through (G : SimpleGraph V) (v : V) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → V, Function.Injective f ∧ Steps G f ∧ v ∈ Set.range f

private lemma steps_map {f : Fin (k + 1) → V} (hs : Steps G f) :
    ∀ ⦃i j⦄, (pathGraph (k + 1)).Adj i j → G.Adj (f i) (f j) := by
  intro i j hij
  rcases pathGraph_adj.mp hij with e | e
  · exact hs e
  · exact (hs e).symm

/-- The forbidden path bounds the search for a maximal length, including at n = 0. -/
private lemma longest_through (hp : ¬Minor (pathGraph (n + 2)) G) (v : V) :
    ∃ k ≤ n, Through G v k ∧ ¬Through G v (k + 1) := by
  classical
  have h₀ : Through G v 0 := by
    refine ⟨fun _ => v, fun i j _ => Fin.ext (by omega), ?_, 0, rfl⟩
    intro i j hij
    omega
  have hbound : ¬Through G v (n + 1) := by
    rintro ⟨f, hf, hs, _⟩
    exact hp (Minor.of_injective f hf (steps_map hs))
  let k := Nat.findGreatest (Through G v) (n + 1)
  have hk : Through G v k := Nat.findGreatest_spec (Nat.zero_le _) h₀
  have hle : k ≤ n + 1 := Nat.findGreatest_le _
  have hne : k ≠ n + 1 := fun h => hbound (h ▸ hk)
  exact ⟨k, by omega, hk, Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega)⟩

private lemma extend_first {f : Fin (k + 1) → V} (hf : Function.Injective f)
    (hs : Steps G f) (hv : v ∈ Set.range f) {y : V} (hy : y ∉ Set.range f)
    (ha : G.Adj (f 0) y) : Through G v (k + 1) := by
  refine ⟨Fin.cons y f, Fin.cons_injective_of_injective hy hf, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.val_zero, Fin.val_succ] at hij
    · omega
    · rename_i j
      have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      simpa only [Fin.cons_zero, Fin.cons_succ, hj] using ha.symm
    · omega
    · simp only [Fin.cons_succ]
      exact hs (by omega)
  · obtain ⟨i, hi⟩ := hv
    exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩

private lemma longest_closed (hc : ¬Minor claw G)
    {f : Fin (k + 1) → V} (hf : Function.Injective f) (hs : Steps G f)
    (hv : v ∈ Set.range f) (hmax : ¬Through G v (k + 1))
    {x y : V} (hx : x ∈ Set.range f) (ha : G.Adj x y) : y ∈ Set.range f := by
  obtain ⟨i, rfl⟩ := hx
  by_contra hy
  by_cases hleft : i = 0
  · subst i
    exact hmax (extend_first hf hs hv hy ha)
  by_cases hright : i = Fin.last k
  · subst i
    let g := fun j : Fin (k + 1) => f j.rev
    have hg : Function.Injective g := fun _ _ he => Fin.rev_inj.mp (hf he)
    have hgs : Steps G g := by
      intro a b hab
      exact (hs (i := b.rev) (j := a.rev) (by simp only [Fin.val_rev]; omega)).symm
    have hgv : v ∈ Set.range g := by
      obtain ⟨j, hj⟩ := hv
      exact ⟨j.rev, by simpa only [g, Fin.rev_rev] using hj⟩
    have hgy : y ∉ Set.range g := by
      rintro ⟨j, hj⟩
      exact hy ⟨j.rev, hj⟩
    exact hmax (extend_first hg hgs hgv hgy (by simpa only [g, Fin.rev_zero] using ha))
  · have hpos : i.val ≠ 0 := fun e => hleft (Fin.ext e)
    have hlt : i.val ≠ k := fun e => hright (Fin.ext e)
    let a : Fin (k + 1) := ⟨i.val - 1, by omega⟩
    let b : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    have ha' : G.Adj (f i) (f a) := (hs (i := a) (j := i) (by dsimp [a]; omega)).symm
    have hb' : G.Adj (f i) (f b) := hs (i := i) (j := b) rfl
    have hab : f a ≠ f b := by
      intro he
      have : i.val - 1 = i.val + 1 := congrArg Fin.val (hf he)
      omega
    exact hc (claw_of_neighbors ha' hb' ha hab (fun e => hy ⟨a, e⟩) (fun e => hy ⟨b, e⟩))

/-- Each component is exactly a path with at most n + 1 vertices. -/
theorem component_ordering (ht : ¬Minor triangle G) (hc : ¬Minor claw G)
    (hp : ¬Minor (pathGraph (n + 2)) G) (v : V) :
    ∃ k ≤ n, ∃ f : Fin (k + 1) → V, Function.Injective f ∧
      Set.range f = {w | G.Reachable v w} ∧
      ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph (k + 1)).Adj i j := by
  obtain ⟨k, hk, ⟨f, hf, hs, hv⟩, hmax⟩ := longest_through hp v
  refine ⟨k, hk, f, hf, ?_, ?_⟩
  · ext w
    change w ∈ Set.range f ↔ G.Reachable v w
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hv
      rw [← hi]
      let g : pathGraph (k + 1) →g G := ⟨f, fun h => steps_map hs h⟩
      exact (preconnected_pathGraph _ i j).map g
    · intro h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact hv
      | tail _ ha ih => exact longest_closed hc hf hs hv hmax ih ha
  · intro i j
    refine ⟨fun ha => ?_, fun h => steps_map hs h⟩
    apply pathGraph_adj.mpr
    have hne : i ≠ j := fun e => ha.ne (congrArg f e)
    have h₁ : ¬i.val + 1 < j.val := fun h => ht (triangle_of_chord hf hs h ha)
    have h₂ : ¬j.val + 1 < i.val := fun h => ht (triangle_of_chord hf hs h ha.symm)
    omega

/-- Each connected component is isomorphic to a path on at most n + 1 vertices. -/
def BoundedPaths (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ v : V, ∃ k ≤ n, ∃ f : Fin (k + 1) → V, Function.Injective f ∧
    Set.range f = {w | G.Reachable v w} ∧
    ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph (k + 1)).Adj i j

/-- Coordinates on the component, extended arbitrarily away from it. -/
theorem component_path (h : BoundedPaths G n) (v : V) :
    ∃ f : V → Fin (n + 1), Set.InjOn f {w | G.Reachable v w} ∧
      ∀ ⦃x y⦄, G.Reachable v x → G.Adj x y →
        (f x).val + 1 = (f y).val ∨ (f y).val + 1 = (f x).val := by
  obtain ⟨k, hk, g, _, hR, hAdj⟩ := h v
  let r := Function.invFun g
  have hr (x : V) (hx : G.Reachable v x) : g (r x) = x :=
    Function.invFun_eq (show x ∈ Set.range g from hR.symm ▸ hx)
  let h := Nat.succ_le_succ hk
  refine ⟨Fin.castLE h ∘ r, ?_, ?_⟩
  · intro x hx y hy e
    have er : r x = r y := Fin.castLE_injective h e
    exact (hr x hx).symm.trans ((congrArg g er).trans (hr y hy))
  · intro x y hx hxy
    have he : G.Adj (g (r x)) (g (r y)) := by
      rw [hr x hx, hr y (hx.trans hxy.reachable)]
      exact hxy
    have hs := pathGraph_adj.mp ((hAdj _ _).mp he)
    exact hs

/-- Use the code of a representative to assign each component a separate copy. -/
theorem minor_of_components [Countable V] (h : BoundedPaths G n) : Minor G (U n) := by
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat V
  choose p hinj hadj using component_path h
  let r (x : V) := (G.connectedComponentMk x).out
  have hr (x : V) : G.Reachable (r x) x :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq
  refine Minor.of_injective (fun x => (code (r x), p (r x) x)) ?_ ?_
  · intro x y he
    have hrep : r x = r y := hcode (congrArg Prod.fst he)
    have hp : p (r x) x = p (r y) y := congrArg Prod.snd he
    rw [← hrep] at hp
    exact hinj (r x) (hr x) (show G.Reachable (r x) y by rw [hrep]; exact hr y) hp
  · intro x y hxy
    have hrep : r x = r y := congrArg (fun c : G.ConnectedComponent => c.out)
      (ConnectedComponent.sound hxy.reachable)
    refine ⟨congrArg code hrep, ?_⟩
    change (pathGraph (n + 1)).Adj (p (r x) x) (p (r y) y)
    rw [← hrep]
    exact pathGraph_adj.mpr (hadj (r x) (hr x) hxy)

end CofiniteChain
