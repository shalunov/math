import SmallSpectrum16412

/-! The published profile is equivalent to the literal condition on the
least internal subgroup containing all commutators. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {D p : M.obj}

def ContainsCommutators (G : GroupCode M) (D : M.obj) : Prop :=
  G.subgroup D ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier → M.mem (G.comm x y) D

def Derived (G : GroupCode M) (D : M.obj) : Prop :=
  ContainsCommutators G D ∧ ∀ B, ContainsCommutators G B → M.sub D B

def CommutatorFormula (N : ZFCModel.{u}) (A m e i D : N.obj) : Prop :=
  N.sub D A ∧ N.mem e D ∧
    (∀ x z, N.mem x D → N.atPair i x z → N.mem z D) ∧
    (∀ x y z, N.mem x D → N.mem y D → MulAt N m x y z → N.mem z D) ∧
    ∀ x y a b t u z, N.mem x A → N.mem y A → N.atPair i x a → N.atPair i y b →
      MulAt N m x y t → MulAt N m a b u → MulAt N m t u z → N.mem z D

theorem commutator_iff :
    ContainsCommutators G D ↔ CommutatorFormula M G.carrier G.mul G.id G.inv D := by
  constructor
  · rintro ⟨h,comm⟩
    refine ⟨h.1,h.2.1,?_,?_,?_⟩
    · intro x y hx e
      rw [← map_at G.unary e]
      exact h.2.2.1 _ hx
    · intro x y z hx hy e
      rw [← prod_unique G e]
      exact h.2.2.2 _ _ hx hy
    · intro x y a b t u z hx hy ea eb et eu ez
      rw [← prod_unique G ez,← prod_unique G et,← prod_unique G eu,
        ← map_at G.unary ea,← map_at G.unary eb]
      exact comm _ _ hx hy
  · rintro ⟨le,id,iv,mul,comm⟩
    refine ⟨⟨le,id,fun _ h => iv _ _ h (G.unary.2 _ (le _ h)).2,
      fun _ _ hx hy => mul _ _ _ hx hy (prod_graph G (le _ hx) (le _ hy))⟩,?_⟩
    intro x y hx hy
    have ia := G.unary.2 _ hx
    have ib := G.unary.2 _ hy
    exact comm _ _ _ _ _ _ _ hx hy ia.2 ib.2 (prod_graph G hx hy) (prod_graph G ia.1 ib.1)
      (prod_graph G (prod_mem G hx hy) (prod_mem G ia.1 ib.1))

theorem derived_exists (G : GroupCode M) : ∃ D, Derived G D := by
  obtain ⟨D,hD⟩ := M.cut G.carrier (push G.carrier (push G.mul (push G.id (M.env G.inv))))
    (fun s => ∀ B, CommutatorFormula M (s 1) (s 2) (s 3) (s 4) B → M.mem (s 0) B)
    (by unfold CommutatorFormula MulAt; sets16410)
  have spec (x) : M.mem x D ↔ M.mem x G.carrier ∧ ∀ B, ContainsCommutators G B → M.mem x B :=
    (hD _).trans (and_congr_right fun _ => forall_congr' fun _ =>
      imp_congr (commutator_iff (G := G)).symm Iff.rfl)
  have sub : M.sub D G.carrier := fun _ h => ((spec _).mp h).1
  have minimal (B) (hb : ContainsCommutators G B) : M.sub D B :=
    fun _ h => ((spec _).mp h).2 _ hb
  refine ⟨D,⟨⟨sub,(spec _).mpr ⟨G.unit_mem,fun _ hb => hb.1.2.1⟩,?_,?_⟩,?_⟩,minimal⟩
  · intro x hx
    exact (spec _).mpr ⟨(G.unary.2 _ (sub _ hx)).1,
      fun _ hb => hb.1.2.2.1 _ (minimal _ hb _ hx)⟩
  · intro x y hx hy
    exact (spec _).mpr ⟨prod_mem G (sub _ hx) (sub _ hy),
      fun _ hb => hb.1.2.2.2 _ _ (minimal _ hb _ hx) (minimal _ hb _ hy)⟩
  · intro x y hx hy
    exact (spec _).mpr ⟨prod_mem G (prod_mem G hx hy)
      (prod_mem G (G.unary.2 _ hx).1 (G.unary.2 _ hy).1),fun _ hb => hb.2 _ _ hx hy⟩

def literalGuests (N : ZFCModel.{u}) (p : N.obj) : Guests N := fun G =>
  (∀ F, N.sub F G.carrier → FiniteSet N F →
    ∃ d, G.subgroup d ∧ N.sub F d ∧ FiniteSet N d) ∧
  (∃ D, Derived G D ∧ N.AtMost D p ∧ ∀ z, N.mem z D → G.central z) ∧
  ∀ x, N.mem x G.carrier →
    (p = N.two → G.powerOne x (N.succ (N.succ N.two))) ∧ (p ≠ N.two → G.powerOne x p)

theorem restricted_eq (N : ZFCModel.{u}) (p : N.obj) :
    restricted N p = literalGuests N p := by
  funext G
  apply propext
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨B,hb,l,c,comm⟩ := h.classAndDerived
    obtain ⟨D,d⟩ := derived_exists G
    have sub := d.2 _ ⟨hb,comm⟩
    exact ⟨h.locallyFinite,⟨_,d,subsmall (M := N) sub l,fun _ hx => c _ (sub _ hx)⟩,h.exponent⟩
  · rintro ⟨lf,⟨D,d,le,c⟩,exp⟩
    exact ⟨G.carrier,⟨antisymm (M := N) (N.refl_bound _) (N.refl_bound _),
      lf,⟨D,d.1.1,le,c,d.1.2⟩,exp⟩⟩

end IU16410.Spectrum
