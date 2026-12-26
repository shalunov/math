import InternalGroups

/-!
The topological predicates of §16.4.10, evaluated internally to M.
A basis uses an internal relation indexed by the proposed upper bound.
Only sections that are open need be used. Metrizability of a Hausdorff
topological group is expressed by first countability (Birkhoff–Kakutani).
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU16410

variable {M : ZFCModel.{u}}

/-- Intersections of two open sets are open, as are internal unions. -/
structure GroupTopology (G : GroupCode M) (t : M.obj) : Prop where
  subsets : ∀ U, M.mem U t → M.sub U G.carrier
  empty : M.mem M.empty t
  univ : M.mem G.carrier t
  unions : ∀ F, M.sub F t → M.mem (M.sUnion F) t
  inter : ∀ U V W, M.mem U t → M.mem V t →
    (∀ z, M.mem z W ↔ M.mem z U ∧ M.mem z V) → M.mem W t
  mul : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ U, M.mem U t → M.mem (G.prod x y) U →
      ∃ V W, M.mem V t ∧ M.mem W t ∧ M.mem x V ∧ M.mem y W ∧
        ∀ a b, M.mem a V → M.mem b W → M.mem (G.prod a b) U
  inv : ∀ x, M.mem x G.carrier → ∀ U, M.mem U t → M.mem (G.inverse x) U →
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ a, M.mem a V → M.mem (G.inverse a) U

/-- An index i names the ith section of a relation R on points and indices. -/
def Refines (M : ZFCModel.{u}) (t R k x U : M.obj) : Prop :=
  ∃ i V, M.mem i k ∧ M.mem V t ∧ M.mem x V ∧ M.sub V U ∧
    ∀ y, M.mem y V ↔ M.atPair R y i

structure MetrizableSIN (G : GroupCode M) (t : M.obj) : Prop extends GroupTopology G t where
  hausdorff : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
    ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧
      ∀ z, M.mem z U → ¬M.mem z V
  firstCountable : ∀ x, M.mem x G.carrier →
    ∃ R, ∀ U, M.mem U t → M.mem x U → Refines M t R M.omega x U
  sin : ∀ U, M.mem U t → M.mem G.id U →
    ∃ V, M.mem V t ∧ M.mem G.id V ∧ M.sub V U ∧
      ∀ g x, M.mem g G.carrier → M.mem x V →
        M.mem (G.prod (G.prod g x) (G.inverse g)) V

def WeightLE (G : GroupCode M) (t k : M.obj) : Prop :=
  ∃ R, ∀ U, M.mem U t → ∀ x, M.mem x G.carrier → M.mem x U → Refines M t R k x U

def WeightEq (G : GroupCode M) (t k : M.obj) : Prop :=
  WeightLE G t k ∧ ∀ ν, M.Card ν → M.mem ν k → ¬WeightLE G t ν

/-- The guest topology coincides with the induced topology, at each point. -/
def Induces (G _H : GroupCode M) (s t f : M.obj) : Prop :=
  (∀ V, M.mem V t → ∀ x, M.mem x G.carrier → M.mem (M.app f x) V →
    ∃ U, M.mem U s ∧ M.mem x U ∧ ∀ y, M.mem y U → M.mem (M.app f y) V) ∧
  (∀ U, M.mem U s → ∀ x, M.mem x G.carrier → M.mem x U →
    ∃ V, M.mem V t ∧ M.mem (M.app f x) V ∧
      ∀ y, M.mem y G.carrier → M.mem (M.app f y) V → M.mem y U)

def TopEmbedding (G H : GroupCode M) (s t f : M.obj) : Prop :=
  Embedding G H f ∧ Induces G H s t f

def UniversalSIN (N : ZFCModel.{u}) (k : N.obj) : Prop :=
  ∃ H : GroupCode N, ∃ t, MetrizableSIN H t ∧ WeightEq H t k ∧
    ∀ G : GroupCode N, ∀ s, MetrizableSIN G s → WeightLE G s k →
      ∃ f, TopEmbedding G H s t f

private theorem singleton_iff (x y : M.obj) : M.mem y (M.singleton x) ↔ y = x :=
  (M.laws.pair_spec x x y).trans ⟨fun h => h.elim id id, Or.inl⟩

theorem ordered_inj {x y u v : M.obj}
    (h : M.ordered x y = M.ordered u v) : x = u ∧ y = v := by
  have get {a b c d : M.obj} (e : M.ordered a b = M.ordered c d) :
      c = a ∧ (b = c ∨ b = d) := by
    have hl : M.mem (M.singleton a) (M.ordered c d) :=
      e ▸ (M.laws.pair_spec _ _ _).mpr (Or.inl rfl)
    have hr : M.mem (M.pair a b) (M.ordered c d) :=
      e ▸ (M.laws.pair_spec _ _ _).mpr (Or.inr rfl)
    constructor
    · apply (singleton_iff (M := M) a c).mp
      rcases (M.laws.pair_spec _ _ _).mp hl with hs | hs <;>
        rw [hs] <;> exact (M.laws.pair_spec _ _ _).mpr (Or.inl rfl)
    · have hb : M.mem b (M.pair a b) := (M.laws.pair_spec _ _ _).mpr (Or.inr rfl)
      rcases (M.laws.pair_spec _ _ _).mp hr with hs | hs
      · rw [hs] at hb
        exact Or.inl ((singleton_iff (M := M) c b).mp hb)
      · rw [hs] at hb
        exact (M.laws.pair_spec _ _ _).mp hb
  have hx := (get h.symm).1
  refine ⟨hx, ?_⟩
  rcases (get h).2 with hy | hy
  · rcases (get h.symm).2 with hv | hv
    · exact hy.trans (hx.symm.trans hv.symm)
    · exact hv.symm
  · exact hy

private theorem singleton_subset {x A : M.obj} (hx : M.mem x A) : M.sub (M.singleton x) A := by
  intro y hy
  rw [(singleton_iff (M := M) _ _).mp hy]
  exact hx

private theorem singleton_open {x A : M.obj} (hx : M.mem x A) :
    M.mem (M.singleton x) (M.power A) :=
  (M.laws.power_spec _ _).mpr (singleton_subset hx)

theorem discreteSIN (G : GroupCode M) : MetrizableSIN G (M.power G.carrier) := by
  have hs (x : M.obj) : M.mem x (M.singleton x) := (singleton_iff (M := M) _ _).mpr rfl
  refine ⟨⟨fun _ => (M.laws.power_spec _ _).mp, (M.laws.power_spec _ _).mpr ?_,
    (M.laws.power_spec _ _).mpr (fun _ h => h), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun x hx => False.elim (M.laws.empty_spec x hx)
  · intro F hF
    apply (M.laws.power_spec _ _).mpr
    intro x hx
    obtain ⟨U,hU,hu⟩ := (M.laws.union_spec _ _).mp hx
    exact (M.laws.power_spec _ _).mp (hF U hU) x hu
  · intro U V W hU _ hW
    exact (M.laws.power_spec _ _).mpr (fun z hz =>
      (M.laws.power_spec _ _).mp hU z ((hW z).mp hz).1)
  · intro x y hx hy U _ hu
    refine ⟨M.singleton x, M.singleton y, singleton_open hx, singleton_open hy, hs x, hs y, ?_⟩
    intro a b ha hb
    rw [(singleton_iff (M := M) _ _).mp ha, (singleton_iff (M := M) _ _).mp hb]
    exact hu
  · intro x hx U _ hu
    refine ⟨M.singleton x, singleton_open hx, hs x, ?_⟩
    intro a ha
    rw [(singleton_iff (M := M) _ _).mp ha]
    exact hu
  · intro x y hx hy hne
    refine ⟨M.singleton x, M.singleton y, singleton_open hx, singleton_open hy, hs x, hs y, ?_⟩
    intro z hz hz'
    exact hne (((singleton_iff (M := M) _ _).mp hz).symm.trans
      ((singleton_iff (M := M) _ _).mp hz'))
  · intro x hx
    refine ⟨M.singleton (M.ordered x M.empty), ?_⟩
    intro U _ hu
    refine ⟨M.empty, M.singleton x, M.laws.infinity.1.1, singleton_open hx, hs x,
      singleton_subset hu, ?_⟩
    intro y
    unfold Sets.atPair
    rw [singleton_iff, singleton_iff]
    exact ⟨fun h => by rw [h], fun h => (ordered_inj (M := M) h).1⟩
  · intro U _ hu
    refine ⟨M.singleton G.id, singleton_open G.unit_mem, hs G.id, singleton_subset hu, ?_⟩
    intro g x hg hx
    rw [(singleton_iff (M := M) _ _).mp hx]
    apply (singleton_iff (M := M) _ _).mpr
    change M.productAt G.mul (M.productAt G.mul g G.id) (M.app G.inv g) = G.id
    rw [(G.unit_law g hg).2, (G.inv_law g hg).2]

/-- The graph of an injection into k, read by fibers, is a basis of singletons. -/
theorem discreteWeightLE (G : GroupCode M) {k : M.obj} (h : M.AtMost G.carrier k) :
    WeightLE G (M.power G.carrier) k := by
  obtain ⟨f, hf, hi⟩ := h
  refine ⟨f, ?_⟩
  intro U _ x hx hu
  refine ⟨M.app f x, M.singleton x, (hf.2 x hx).1, singleton_open hx,
    (singleton_iff (M := M) _ _).mpr rfl, singleton_subset hu, ?_⟩
  intro y
  rw [singleton_iff]
  constructor
  · intro hy
    rw [hy]
    exact (hf.2 x hx).2
  · intro hy
    obtain ⟨z,hz,he⟩ := hf.1 _ hy
    obtain ⟨hyz,hxz⟩ := ordered_inj (M := M) he
    exact hyz.trans (hi x z hx hz hxz).symm

end IU16410

#print axioms IU16410.discreteSIN
#print axioms IU16410.discreteWeightLE
