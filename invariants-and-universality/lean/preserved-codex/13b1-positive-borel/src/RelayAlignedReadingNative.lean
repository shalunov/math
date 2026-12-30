import RelayAlignedValuesNative
import RelayAlignedProjectionNative
import RelayAlignedChosenNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- A single relabeling reads the unary extender table in p. Its
specification is independent of the stage arrow and quotient. -/
structure NominalSeedReading (M : ZFCModel.{0}) (ℓ I K E₁ p R Y : M.obj) : Prop where
  labels : M.Map R ℓ Y
  read : ∀ s, M.mem s I → ∃ z, SeedPullFunc M s R z ∧
    ∀ C, M.sub C K → (M.mem s (M.app E₁ C) ↔ M.mem z (M.app p C))

/-- Select all the factor seeds inside the model from the unary tests.
All scalar sections and projection equations are consequences. -/
theorem actual_aligned_readings
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V E₁ E₂ G W₀ q X Y' p r : M.obj}
    (w : NominalIssuer M δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K Z V E₁ E₂ G W₀ q)
    (el : Elementary M X Y' p) (tx : M.isTrans X) (ty : M.isTrans Y')
    (inc : M.sub (M.app W δ) X) (read : NominalSeedReading M ℓ I K E₁ p r Y') :
    ∃ U, M.Map U I Y' ∧ (∀ s, M.mem s I → SeedPullFunc M s r (M.app U s)) ∧
      (∀ s, M.mem s I → ∀ a, M.sub a K → (M.mem s (M.app j a) ↔ M.mem (M.app U s) (M.app p a))) ∧
      (∀ s, M.mem s I → M.mem (M.app U s) (M.app p (M.app D s)) ∧
        SeedSection M p (M.app D s) (M.app U s) (M.app F s)) ∧
      ∀ s t, M.mem s I → M.mem t I → M.atPair O s t →
        M.app (M.app p (M.app P (M.ordered s t))) (M.app U t) = M.app U s := by
  have d := o.seeds.coordinates
  have dx s (si : M.mem s I) := inc _ (d.domains.2 _ si).1
  have sub s (si : M.mem s I) : M.sub (M.app D s) K :=
    fun _ u => (c.tuples _).mpr ⟨_,(d.lengths.2 _ si).1,(d.stock _ si _).mp u⟩
  have sp s (si : M.mem s I) := (c.read₁ _ s (sub _ si)).mpr ⟨si,(o.sections _ si).1⟩
  obtain ⟨J₀,rel⟩ := M.relate I Y' (push r (push E₁ (M.env p)))
    (fun v => SeedPullFunc M (v 0) (v 2) (v 1) ∧
      ∀ a b e, M.atPair (v 3) a b → M.atPair (v 4) a e → (M.mem (v 0) b ↔ M.mem (v 1) e))
    (by unfold SeedPullFunc; sets16410)
  change M.Rel I Y' J₀ (fun s z => SeedPullFunc M s r z ∧
    ∀ a b e, M.atPair E₁ a b → M.atPair p a e → (M.mem s b ↔ M.mem z e)) at rel
  obtain ⟨U,um,ur⟩ := select rel (by
    intro s si
    obtain ⟨z,zr,ev⟩ := read.read _ si
    have zd := (ev _ (sub _ si)).mp (sp _ si)
    refine ⟨z,ty _ (el.1.2 _ (dx _ si)).1 _ zd,zr,?_⟩
    intro a b e ab ae
    rw [← map_at c.table ab,← map_at el.1 ae]
    exact ev _ ((M.laws.power_spec _ _).mp (pair_domain c.table ab).1))
  have test s (si : M.mem s I) a (ak : M.sub a K) :
      M.mem s (M.app j a) ↔ M.mem (M.app U s) (M.app p a) := by
    have ax := inc _ (rank_subset_mem w.v c.domain ak)
    have aa := (c.table.2 _ ((M.laws.power_spec _ _).mpr ak)).2
    have eq := (ur _ si).2 _ _ _ aa (el.1.2 _ ax).2
    rwa [c.read₁ _ _ ak,and_iff_right si] at eq
  have atD s (si : M.mem s I) := (test s si _ (sub _ si)).mp (o.sections _ si).1
  have fix := (actual_selected_omega_fixed el tx ty (inc _ (rank_omega_mem w.h w.v))).2
  have kx := inc _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have coord s (si : M.mem s I) i (ii : M.mem i (M.app N s)) :
      M.app (M.app U s) i = M.app r (M.app s i) := by
    have nx := inc _ (w.v.trans w.h.1.1 (at_top _ _) _ (rank_omega_mem w.h w.v) _
      (d.lengths.2 _ si).1)
    have m := (elementary_full_function_space el tx ty nx kx (dx _ si)
      (d.stock _ si) _ (um.2 _ si).1).mp (atD _ si)
    have is' := (d.labels _ si).2 _ ii
    exact map_at m (((ur _ si).1 _ _).mpr ⟨_,is'.2,(read.labels.2 _ is'.1).2⟩)
  refine ⟨U,um,fun _ si => (ur _ si).1,test,fun _ si => ⟨atD _ si,?_⟩,?_⟩
  · intro a
    exact ((o.sections _ si).2 a).trans (and_congr_right fun ad =>
      test _ si _ (fun _ za => sub _ si _ (ad _ za)))
  · intro s t si ti st
    obtain ⟨_,_,_,pm,_⟩ := d.read _ _ si ti st
    have moved := elementary_literal_map_image el tx ty (dx _ ti) (dx _ si)
      (inc _ (d.projections.2 _ st).1) pm
    have atz := moved.2 _ (atD _ ti)
    exact actual_aligned_projection w.h w.v d inc el tx ty kx fix si ti st
      (coord _ si) (coord _ ti) (atD _ si) (atD _ ti) atz.1 atz.2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
