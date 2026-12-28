import RelayMultiSeedFactorNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

/-- The dependent stock of all source-rank functions for each support
is assembled by actual Separation and Replacement in one model. -/
theorem full_source_function_roster (V : ZFCModel.{0}) (C X A : V.obj) :
    ∃ K, V.Map K C (V.power X) ∧
      ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A := by
  obtain ⟨K,rel⟩ := V.relate C (V.power X) (push X (V.env A))
    (fun q => ∀ f, V.mem f (q 1) ↔ V.mem f (q 2) ∧ SupportMap V f (q 0) (q 3))
    (by unfold SupportMap; sets16410)
  change V.Rel C (V.power X) K (fun D S =>
    ∀ f, V.mem f S ↔ V.mem f X ∧ SupportMap V f D A) at rel
  obtain ⟨m,p⟩ := rel.map (by
    intro D dc
    obtain ⟨S,s⟩ := V.cut X (push D (V.env A))
      (fun q => SupportMap V (q 0) (q 1) (q 2)) (by unfold SupportMap; sets16410)
    change ∀ f, V.mem f S ↔ V.mem f X ∧ SupportMap V f D A at s
    refine ⟨S,(V.laws.power_spec _ _).mpr (fun u hu => ((s _).mp hu).1),s,?_⟩
    intro S' _ r
    exact V.laws.ext _ _ (fun x => (r _).trans (s _).symm))
  exact ⟨K,m,fun D dc f => (p _ dc _).trans (and_congr Iff.rfl supportMap_iff)⟩

def CutoffRepresentative (V : ZFCModel.{0}) (G ell r : V.obj) :=
  ∃ n D z f b, V.atPair G n D ∧ SupportMap V z n ell ∧
    b = V.ordered D z ∧ r = V.ordered b f

/-- Restrict the whole genuine factor map to exactly the finite ordinal
seeds below the chosen cutoff, and form its actual in-model range. -/
theorem cutoff_factor_range {V : ZFCModel.{0}} {R Q A G ell j : V.obj}
    (qm : V.Map Q R A)
    (val : ∀ r u, V.mem r R → (V.atPair Q r u ↔ multiSeedValue V j r u)) :
    ∃ R' Q' U, (∀ r, V.mem r R' ↔ V.mem r R ∧ CutoffRepresentative V G ell r) ∧
      V.Map Q' R' U ∧ V.sub U A ∧
      (∀ u, V.mem u U ↔ ∃ r, V.mem r R' ∧ V.atPair Q' r u) ∧
      (∀ r u, V.mem r R' → (V.atPair Q' r u ↔ multiSeedValue V j r u)) := by
  obtain ⟨R',s⟩ := V.cut R (push G (V.env ell))
    (fun q => ∃ n D z f b, V.atPair (q 1) n D ∧ SupportMap V z n (q 2) ∧
      b = V.ordered D z ∧ q 0 = V.ordered b f) (by unfold SupportMap; sets16410)
  change ∀ r, V.mem r R' ↔ V.mem r R ∧ CutoffRepresentative V G ell r at s
  have sub : V.sub R' R := fun x h => ((s x).mp h).1
  obtain ⟨Q',rr⟩ := V.relate R' A (V.env Q) (fun q => V.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change V.Rel R' A Q' (V.atPair Q) at rr
  have m := (rr.map (by
    intro t ht
    have uq := qm.2 _ (sub _ ht)
    exact ⟨_,uq.1,uq.2,fun _ _ p => (map_at qm p).symm⟩)).1
  obtain ⟨U,u⟩ := V.cut A (V.env Q') (fun q => ∃ r, V.atPair (q 1) r (q 0)) (by sets16410)
  change ∀ x, V.mem x U ↔ V.mem x A ∧ ∃ t, V.atPair Q' t x at u
  have ur x : V.mem x U ↔ ∃ t, V.mem t R' ∧ V.atPair Q' t x := by
    constructor
    · intro hx
      obtain ⟨_,t,hit⟩ := (u _).mp hx
      exact ⟨t,(pair_domain m hit).1,hit⟩
    · rintro ⟨t,_,hit⟩
      exact (u _).mpr ⟨(pair_domain m hit).2,t,hit⟩
  have mr : V.Map Q' R' U :=
    ⟨m.1,fun t tr => ⟨(ur _).mpr ⟨t,tr,(m.2 _ tr).2⟩,(m.2 _ tr).2⟩⟩
  refine ⟨R',Q',U,s,mr,fun x h => ((u _).mp h).1,ur,?_⟩
  intro t x h
  constructor
  · intro q
    exact (val _ _ (sub _ h)).mp ((rr.2 _ _ h (pair_domain m q).2).mp q)
  · intro v
    have q := (val _ _ (sub _ h)).mpr v
    exact (rr.2 _ _ h (pair_domain qm q).2).mpr q

end IU13B2.Dyadic.InternalTree.Loom
