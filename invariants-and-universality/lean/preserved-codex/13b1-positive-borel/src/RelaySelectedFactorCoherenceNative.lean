import RelaySharedCopyReceiversNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- Pullback along the composite and successive pullbacks have the same
representative in the third stock. The three canonical factor graphs
therefore commute on every point of the first quotient. -/
theorem actual_selected_seed_factor_cocycle
    {U V W A F F' F'' H H' H'' T T' T'' q q' q'' P P' P'' k k' k'' : M.obj}
    (I : ExactSeedQuotient M U F A H T q)
    (J : ExactSeedQuotient M V F' A H' T' q')
    (K : ExactSeedQuotient M W F'' A H'' T'' q'')
    (pm : M.Map P V U) (pm' : M.Map P' W V) (pm'' : M.Map P'' W U)
    (co : ∀ t, M.mem t W → M.app P'' t = M.app P (M.app P' t))
    (km : M.Map k T T') (km' : M.Map k' T' T'') (km'' : M.Map k'' T T'')
    (a : SeedFactorCode M P q q' k) (b : SeedFactorCode M P' q' q'' k')
    (c : SeedFactorCode M P'' q q'' k'') :
    ∀ x, M.mem x T → M.app k'' x = M.app k' (M.app k x) := by
  intro x xt
  obtain ⟨f,fh,rfl⟩ := I.onto _ xt
  have fm := (I.stock _).mp fh
  obtain ⟨g,gm,fg⟩ := actual_seed_pull_function pm fm
  obtain ⟨h,hm,gh⟩ := actual_seed_pull_function pm' gm
  obtain ⟨u,um,fu⟩ := actual_seed_pull_function pm'' fm
  have same : u = h := by
    apply M.map_ext um hm
    intro t tw
    rw [seed_pull_function_read pm'' fm um fu tw,co _ tw,
      seed_pull_function_read pm' gm hm gh tw,
      seed_pull_function_read pm fm gm fg (pm'.2 _ tw).1]
  have qf := (I.map.2 _ fh).2
  have qg := (J.map.2 _ ((J.stock _).mpr gm)).2
  have qh := (K.map.2 _ ((K.stock _).mpr hm)).2
  have qu := (K.map.2 _ ((K.stock _).mpr um)).2
  have first := map_at km ((a _ _).mpr ⟨f,g,qf,qg,fg⟩)
  have second := map_at km' ((b _ _).mpr ⟨g,h,qg,qh,gh⟩)
  have direct := map_at km'' ((c _ _).mpr ⟨f,u,qf,qu,fu⟩)
  rw [direct,first,second,same]

/-- The canonical factor of an identity projection fixes every point. -/
theorem actual_selected_seed_factor_identity
    {U A F H T q P k : M.obj}
    (I : ExactSeedQuotient M U F A H T q) (pm : M.Map P U U)
    (idP : ∀ t, M.mem t U → M.app P t = t)
    (km : M.Map k T T) (a : SeedFactorCode M P q q k) :
    ∀ x, M.mem x T → M.app k x = x := by
  intro x xt
  obtain ⟨f,fh,rfl⟩ := I.onto _ xt
  have fm := (I.stock _).mp fh
  obtain ⟨g,gm,fg⟩ := actual_seed_pull_function pm fm
  have same : g = f := by
    apply M.map_ext gm fm
    intro t tu
    rw [seed_pull_function_read pm fm gm fg tu,idP _ tu]
  have qg := (I.map.2 _ ((I.stock _).mpr gm)).2
  exact (map_at km ((a _ _).mpr ⟨f,g,(I.map.2 _ fh).2,qg,fg⟩)).trans
    (congrArg (M.app q) same)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
