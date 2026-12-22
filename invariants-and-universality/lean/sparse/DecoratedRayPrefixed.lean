module

public import InvariantsAndUniversality.Universality.RootValency.RootContext
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
universe u
namespace IU.Root
open scoped Cardinal

theorem neighbor_preimage_of_fillsStar {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) {x : V} {z : W}
    (hstar : FillsStar G H f x) (hz : H.Adj (f x) z) :
    ∃ y, G.Adj x y ∧ f y = z := by
  change z ∈ H.neighborSet (f x) at hz
  rw [← hstar] at hz
  exact hz

/-- The graph-theoretic property "at least two neighbours". -/
def HasTwoNeighbors {V : Type u} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

def LeafNeighbors {V : Type u} (G : SimpleGraph V) (x : V) : Type u :=
  {v : V // G.Adj x v ∧ ¬ HasTwoNeighbors G v}

theorem hasTwoNeighbors_image_iff {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (hstar : ∀ x, FillsStar G H f x) (x : V) :
    HasTwoNeighbors H (f x) ↔ HasTwoNeighbors G x := by
  constructor
  · rintro ⟨y, z, hy, hz, hyz⟩
    obtain ⟨y', hy', rfl⟩ := neighbor_preimage_of_fillsStar f (hstar x) hy
    obtain ⟨z', hz', rfl⟩ := neighbor_preimage_of_fillsStar f (hstar x) hz
    exact ⟨y', z', hy', hz', fun h => hyz (congrArg f h)⟩
  · rintro ⟨y, z, hy, hz, hyz⟩
    exact ⟨f y, f z, f.map_adj hy, f.map_adj hz, fun h => hyz (hf h)⟩

/-- A fully filled star at every vertex makes connected reachability absolute. -/
theorem range_eq_reachable_of_fillsStar {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hstar : ∀ x, FillsStar G H f x)
    (o : V) (hconn : ∀ v, G.Reachable o v) :
    Set.range f = {w | H.Reachable (f o) w} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    exact (hconn v).map f
  · intro w hw
    have h := (H.reachable_iff_reflTransGen (f o) w).mp hw
    clear hw
    induction h with
    | refl => exact Set.mem_range_self o
    | tail _ hyz ih =>
      obtain ⟨y, rfl⟩ := ih
      obtain ⟨z, _, hz⟩ := neighbor_preimage_of_fillsStar f (hstar y) hyz
      exact ⟨z, hz⟩

noncomputable def leafNeighborsImageEquiv {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (hstar : ∀ x, FillsStar G H f x) (x : V) :
    LeafNeighbors G x ≃ LeafNeighbors H (f x) := by
  let e : LeafNeighbors G x → LeafNeighbors H (f x) :=
    fun y => ⟨f y.1, f.map_adj y.2.1,
      fun h => y.2.2 ((hasTwoNeighbors_image_iff f hf hstar y.1).mp h)⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro y z h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · intro y
    obtain ⟨z, hz, hzy⟩ := neighbor_preimage_of_fillsStar f (hstar x) y.2.1
    refine ⟨⟨z, hz, ?_⟩, Subtype.ext hzy⟩
    intro h
    exact y.2.2 (hzy ▸ (hasTwoNeighbors_image_iff f hf hstar z).mpr h)

def rayLeaves (s : ℕ → Bool) (n : ℕ) : ℕ := if s n then 3 else 2

inductive RayVertex (s : ℕ → Bool) : Type u
  | spine (n : ℕ)
  | leaf (n : ℕ) (k : Fin (rayLeaves s n))

def DecoratedRay (s : ℕ → Bool) : SimpleGraph (RayVertex.{u} s) where
  Adj
    | .spine n, .spine m => n + 1 = m ∨ m + 1 = n
    | .spine n, .leaf m _ => n = m
    | .leaf n _, .spine m => m = n
    | .leaf _ _, .leaf _ _ => False
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    intro x
    cases x with
    | spine n =>
      change ¬ (n+1=n ∨ n+1=n)
      omega
    | leaf => exact id

theorem ray_adj_spine {s : ℕ → Bool} (n : ℕ) :
    (DecoratedRay.{u} s).Adj (.spine n) (.spine (n+1)) := Or.inl rfl

theorem ray_finite_neighborSet {s : ℕ → Bool} (x : RayVertex.{u} s) :
    Finite ((DecoratedRay s).neighborSet x) := by
  cases x with
  | spine n =>
    let T : Set (RayVertex.{u} s) :=
      Set.range (RayVertex.leaf n) ∪ {RayVertex.spine (n+1), RayVertex.spine (n-1)}
    have hT : T.Finite :=
      (Set.finite_range _).union ((Set.finite_singleton _).insert _)
    suffices h : (DecoratedRay s).neighborSet (RayVertex.spine n) ⊆ T from
      (hT.subset h).to_subtype
    intro y hy
    cases y with
    | spine m =>
      change n+1=m ∨ m+1=n at hy
      rcases hy with h | h
      · exact Or.inr (Or.inl (congrArg RayVertex.spine h.symm))
      · have e : m=n-1 := by omega
        exact Or.inr (Or.inr (congrArg RayVertex.spine e))
    | leaf m k =>
      change n=m at hy
      subst m
      exact Or.inl ⟨k, rfl⟩
  | leaf n k =>
    suffices h : (DecoratedRay s).neighborSet (RayVertex.leaf n k) ⊆ {RayVertex.spine n} from
      ((Set.finite_singleton _).subset h).to_subtype
    intro y hy
    cases y with
    | spine m =>
      change m=n at hy
      exact congrArg RayVertex.spine hy
    | leaf => exact False.elim hy

theorem ray_root_reaches {s : ℕ → Bool} (x : RayVertex.{u} s) :
    (DecoratedRay s).Reachable (.spine 0) x := by
  have h (n : ℕ) : (DecoratedRay.{u} s).Reachable (.spine 0) (.spine n) := by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ n ih => exact ih.trans (ray_adj_spine n).reachable
  cases x with
  | spine n => exact h n
  | leaf n k =>
    have e : (DecoratedRay.{u} s).Adj (.spine n) (.leaf n k) := rfl
    exact (h n).trans e.reachable

theorem ray_spine_hasTwo {s : ℕ → Bool} (n : ℕ) :
    HasTwoNeighbors (DecoratedRay.{u} s) (.spine n) := by
  have h1 : 1 < rayLeaves s n := by unfold rayLeaves; split <;> decide
  refine ⟨.spine (n+1), .leaf n ⟨0, Nat.zero_lt_of_lt h1⟩, ray_adj_spine n, rfl, ?_⟩
  intro h
  cases h

theorem ray_leaf_not_hasTwo {s : ℕ → Bool} (n : ℕ) (k : Fin (rayLeaves s n)) :
    ¬ HasTwoNeighbors (DecoratedRay.{u} s) (.leaf n k) := by
  rintro ⟨x, y, hx, hy, hxy⟩
  cases x with
  | leaf => exact hx
  | spine i =>
    cases y with
    | leaf => exact hy
    | spine j =>
      change i = n at hx
      change j = n at hy
      exact hxy (congrArg RayVertex.spine (hx.trans hy.symm))

noncomputable def rayLeafNeighborsEquiv (s : ℕ → Bool) (n : ℕ) :
    Fin (rayLeaves s n) ≃ LeafNeighbors (DecoratedRay.{u} s) (.spine n) := by
  let e : Fin (rayLeaves s n) → LeafNeighbors (DecoratedRay.{u} s) (.spine n) :=
    fun k => ⟨.leaf n k, rfl, ray_leaf_not_hasTwo n k⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b h
    have h' : (RayVertex.leaf n a : RayVertex.{u} s) = .leaf n b := congrArg Subtype.val h
    cases h'
    rfl
  · rintro ⟨v, hv, hf⟩
    cases v with
    | spine m => exact False.elim (hf (ray_spine_hasTwo m))
    | leaf m k =>
      change n=m at hv
      subst m
      exact ⟨k, rfl⟩

/-- Arbitrary-host rooted decoding, even for an injective edge-map, not just an induced map. -/
theorem ray_code_eq_of_same_root {W : Type u} (H : SimpleGraph W)
    {s t : ℕ → Bool} (f : DecoratedRay.{u} s →g H) (g : DecoratedRay.{u} t →g H)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (vf : PreservesValency (DecoratedRay s) H f)
    (vg : PreservesValency (DecoratedRay t) H g)
    (h0 : f (.spine 0) = g (.spine 0)) : s = t := by
  have fs (x : RayVertex s) : FillsStar (DecoratedRay s) H f x := by
    let _ := ray_finite_neighborSet x
    exact fillsStar_of_finite _ _ f hf vf x
  have gs (x : RayVertex t) : FillsStar (DecoratedRay t) H g x := by
    let _ := ray_finite_neighborSet x
    exact fillsStar_of_finite _ _ g hg vg x
  have step (n : ℕ) (hn : f (.spine n) = g (.spine n))
      (hprev : ∀ m, m+1=n → f (.spine m) = g (.spine m)) :
      f (.spine (n+1)) = g (.spine (n+1)) := by
    have ha : H.Adj (g (.spine n)) (f (.spine (n+1))) :=
      hn ▸ f.map_adj (ray_adj_spine n)
    obtain ⟨v, hv, he⟩ := neighbor_preimage_of_fillsStar g (gs (.spine n)) ha
    have hF : HasTwoNeighbors H (f (.spine (n+1))) :=
      (hasTwoNeighbors_image_iff f hf fs _).mpr (ray_spine_hasTwo _)
    cases v with
    | leaf m k =>
      exact False.elim (ray_leaf_not_hasTwo m k
        ((hasTwoNeighbors_image_iff g hg gs _).mp (he.symm ▸ hF)))
    | spine m =>
      change n+1=m ∨ m+1=n at hv
      rcases hv with e | e
      · subst m
        exact he.symm
      · have ee := hf ((hprev m e).trans he)
        have en : m = n+1 := RayVertex.spine.inj ee
        omega
  have hs (n : ℕ) : f (.spine n) = g (.spine n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        exact step n (ih n (by omega)) (fun m hm => ih m (by omega))
  funext n
  let a := (rayLeafNeighborsEquiv s n).trans (leafNeighborsImageEquiv f hf fs (.spine n))
  let b := (rayLeafNeighborsEquiv t n).trans (leafNeighborsImageEquiv g hg gs (.spine n))
  let r : LeafNeighbors H (f (.spine n)) ≃ LeafNeighbors H (g (.spine n)) :=
    Equiv.cast (congrArg (LeafNeighbors H) (hs n))
  have eq : rayLeaves s n = rayLeaves t n := by
    simpa using Fintype.card_congr (a.trans (r.trans b.symm))
  cases hsn : s n <;> cases htn : t n <;> simp_all [rayLeaves]

/-- Exact finite degrees force the image to be an entire ambient component. -/
theorem ray_image_eq_host_component {W : Type u} (H : SimpleGraph W)
    {s : ℕ → Bool} (f : DecoratedRay.{u} s →g H) (hf : Function.Injective f)
    (hv : PreservesValency (DecoratedRay s) H f) :
    Set.range f = {w | H.Reachable (f (.spine 0)) w} := by
  apply range_eq_reachable_of_fillsStar f _ (.spine 0) ray_root_reaches
  intro x
  let _ := ray_finite_neighborSet x
  exact fillsStar_of_finite _ _ f hf hv x

def RealizedRayCodes {W : Type u} (H : SimpleGraph W) : Set (ULift.{u} (ℕ → Bool)) :=
  {s | ∃ f : DecoratedRay.{u} s.down →g H,
    Function.Injective f ∧ PreservesValency (DecoratedRay s.down) H f}

/-- One arbitrary host realizes at most as many different binary ray codes as vertices. -/
theorem mk_realizedRayCodes_le {W : Type u} (H : SimpleGraph W) :
    Cardinal.mk (RealizedRayCodes H) ≤ Cardinal.mk W := by
  classical
  let f (s : RealizedRayCodes H) : DecoratedRay.{u} s.1.down →g H :=
    Classical.choose s.2
  have h (s : RealizedRayCodes H) :
      Function.Injective (f s) ∧ PreservesValency (DecoratedRay s.1.down) H (f s) :=
    Classical.choose_spec s.2
  let e (s : RealizedRayCodes H) : W := f s (.spine 0)
  apply Cardinal.mk_le_of_injective (f := e)
  intro s t hst
  apply Subtype.ext
  apply ULift.ext
  exact ray_code_eq_of_same_root H (f s) (f t) (h s).1 (h t).1 (h s).2 (h t).2 hst

#print axioms range_eq_reachable_of_fillsStar
#print axioms ray_root_reaches
#print axioms ray_image_eq_host_component
#print axioms ray_code_eq_of_same_root
#print axioms mk_realizedRayCodes_le
end IU.Root
