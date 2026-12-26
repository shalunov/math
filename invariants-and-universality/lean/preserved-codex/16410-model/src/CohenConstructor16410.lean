import NiceNames16410

/-! Packaging of the previous internal proofs into the published nominal types.
No new model or consistency predicate is introduced. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
universe u

namespace GenericPair
variable (E : GenericPair.{u})

/-- The outstanding ordinary-name part of the forcing theorem, independent
of niceness, Boolean names, or any ambient type representation. -/
def relationNames : Prop :=
  ∀ A y, E.extension.sub y (E.includeGround A) →
    ∃ a, ∀ x, E.ground.mem x A →
      (E.extension.mem (E.includeGround x) y ↔
        ∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
          E.ground.atPair a x p)

theorem build_names (pres : E.Preserves) (raw : E.relationNames)
    (y : E.extension.obj) (hy : E.extension.mem y (E.extension.power E.extension.omega)) :
    ∃ τ, E.Nice τ ∧ E.Reads τ y := by
  have bound := (E.extension.laws.power_spec _ _).mp hy
  rw [← pres.omega] at bound
  obtain ⟨a,h⟩ := raw _ _ bound
  exact E.nice_of_relation _ _ h

/-- This is the original extension type. Its generic, name valuation,
inclusion of the ground and all parameters are those of E. -/
def complete (gch : E.ground.GCH) (pres : E.Preserves) (raw : E.relationNames) :
    CohenExtension.{u} where
  toGenericPair := E
  gch := gch
  size := E.ground.poset_size (E.ground.ground_sequences gch)
  ccc := E.build_ccc
  preserve := fun _ => pres
  split := E.build_splits
  columns := E.build_columns pres
  names := fun _ => E.build_names pres raw
  enumerate := E.build_roster
  evaluate := E.build_evaluation pres
  sequences := E.ground.ground_sequences
  comparison := E.extension.comparison

theorem complete_continuum (gch : E.ground.GCH) (pres : E.Preserves) (raw : E.relationNames) :
    E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K :=
  extension_continuum (E.complete gch pres raw)

theorem complete_cofinality : E.extension.Cofinality E.extension.omegaOne E.extension.K :=
  E.extension.fixed_cof

end GenericPair

/-- The first missing join. The input is the countable, possibly ill-founded,
ground and its actual filter. The output must have the public valuation
and generation laws, preservation, and ordinary subset readings. -/
def GeneratedPairs : Prop :=
  ∀ (V : ZFCModel.{0}), CountableModel V → V.GCH → ∀ F : GenericFilter V,
    ∃ (E : GenericPair.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.Preserves ∧ E.relationNames

theorem forcing_of_pairs (gen : GeneratedPairs) : ForcingConstruction := by
  intro V cnt gch F
  obtain ⟨E,e,hit,p,r⟩ := gen V cnt gch F
  have h : E.ground.GCH := e ▸ gch
  exact ⟨E.complete h p r,e,hit⟩

/-- The exact four arithmetic and topology fields of NegativeSources are
now theorems. The group-theoretic internalization remains separate. -/
theorem negativeSources_of_central (M : ZFCModel.{u}) (central : CentralOmission M) :
    NegativeSources M :=
  ⟨M.omega_card,M.regular_one,M.limit_cof,metrizable_size M,central⟩

/-- The two internal mathematical inputs from MetricSources. -/
structure MetricInputs (N : ZFCModel.{u}) : Prop where
  metrize : ∀ (G : GroupCode N) (s : N.obj), MetrizableSIN G s → ∃ d, BiMetric G s d
  isometricHost : ∀ k, N.InfiniteCard k → N.mem N.omega k →
    ∃ H : GroupCode N, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
      ∀ G : GroupCode N, ∀ s d, BiMetric G s d → WeightLE G s k →
        ∃ f, Hom G H f ∧ ∀ x y, N.mem x G.carrier → N.mem y G.carrier →
          ∀ q : Radius N, q.small d x y ↔ q.small e (N.app f x) (N.app f y)

theorem MetricInputs.toSources {M : ZFCModel.{u}} (h : MetricInputs M) : MetricSources M :=
  ⟨h.metrize,h.isometricHost,fun _ _ _ _ d hk hu hc w =>
    cardinal_of_weight d.sin w hk hu hc⟩

theorem ground_positive {M : ZFCModel.{u}} (gch : M.GCH) (h : MetricInputs M) :
    AbstractAtK M ∧ MetrizableSINAtK M :=
  positive_both h.toSources M.laws.K_spec.1 (omega_lt_K M) (M.ground_sequences gch)

theorem extension_negative {M : ZFCModel.{u}} (central : CentralOmission M)
    (c : M.Equinum (M.power M.omega) M.K) :
    ContinuumOmission M ∧ ¬ AbstractAtK M ∧ ¬ MetrizableSINAtK M := by
  have n := negativeSources_of_central M central
  exact ⟨⟨M.laws.K_spec,c,M.fixed_cof,two_lt_K M,omission_exact n c⟩,negative_both n c⟩

/-- One fixed GenericPair supplies the original Contrast. -/
theorem contrast_for_pair (E : GenericPair.{u}) (g : E.ground.GCH) (p : E.Preserves)
    (r : E.relationNames) (m : MetricInputs E.ground) (c : CentralOmission E.extension) :
    Contrast (E.complete g p r) :=
  same_models _ m.toSources (negativeSources_of_central _ c)

/-- A conditional proof of the complete printed conclusion using the public
consumer. Each remaining parameter is explicit and model-internal. -/
theorem fixed_contrast_from_pairs
    (prepare : GCHPreparation)
    (gen : GeneratedPairs)
    (metrics : ∀ M : ZFCModel.{0}, M.GCH → MetricInputs M)
    (central : ∀ M : ZFCModel.{0}, CentralOmission M)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧ Consistent ContinuumOmission ∧
      Independent AbstractAtK ∧ Independent MetrizableSINAtK :=
  fixed_cardinal_consistency_contrast prepare (forcing_of_pairs gen)
    (fun M g => (metrics M g).toSources) (fun M => negativeSources_of_central M (central M)) h

end IU16410
