import IU11122CoverUnions

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T I f E U W C n e q : V.obj} {m : N V}

/-- Separate the strict point-mass tier from S, using the extensional
singleton predicate and an actual pair of the probability graph. -/
theorem point_mass_set (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) (q : V.obj) :
    ∃ T, ∀ z, V.mem z T ↔ V.mem z S ∧ V.mem q (V.app η (V.singleton z)) := by
  obtain ⟨_,map⟩ := pr.2.1
  obtain ⟨T,cut⟩ := V.cut S (push c (push η (V.env q))) (fun s =>
    ∃ a v, (∀ y, V.mem y a ↔ y = s 0) ∧ V.mem a (s 1) ∧
      V.atPair (s 2) a v ∧ V.mem (s 3) v) (by int16410)
  refine ⟨T,fun z => (cut z).trans (and_congr_right fun sz => ?_)⟩
  constructor
  · rintro ⟨a,v,one,_,av,mv⟩
    have eq : a = V.singleton z := V.laws.ext _ _ fun y =>
      (one y).trans (Forcing.singleton_iff V.laws z y).symm
    change V.atPair η a v at av
    rw [← eq,map_at map av]
    exact mv
  intro mq
  have me := signed_singleton hs rc sz
  exact ⟨_,_,Forcing.singleton_iff V.laws z,me,(map.2 _ me).2,mq⟩

/-- An injective internal list gives one graph on all of omega.
Inside the domain its entries are singleton events. Elsewhere
the entries are empty. -/
theorem tier_singleton_list (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub T S) (mf : V.Map f I T) (inj : V.InjOn f I) :
    ∃ E, V.Map E V.omega c ∧ Apart V E ∧
      ∀ n, V.mem n V.omega →
        (V.mem n I → V.app E n = V.singleton (V.app f n)) ∧
        (¬ V.mem n I → V.app E n = V.empty) := by
  have em : V.mem V.empty c := rc.1.2.2.1 _ _ _ rc.1.2.1 rc.1.2.1
    (fun y => iff_of_false (V.laws.empty_spec y) (fun h => h.2 h.1))
  obtain ⟨R,rel⟩ := V.relate V.omega c (push I (push f (V.env V.empty))) (fun s =>
    (V.mem (s 0) (s 2) → ∃ z, V.atPair (s 3) (s 0) z ∧ ∀ y, V.mem y (s 1) ↔ y = z) ∧
    (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega c R (fun n a =>
    (V.mem n I → ∃ z, V.atPair f n z ∧ ∀ y, V.mem y a ↔ y = z) ∧
    (¬ V.mem n I → a = V.empty)) at rel
  obtain ⟨E,map,sel⟩ := select rel (by
    intro i _
    by_cases hi : V.mem i I
    · have row := mf.2 i hi
      exact ⟨_,signed_singleton hs rc (sub _ row.1),
        fun _ => ⟨_,row.2,Forcing.singleton_iff V.laws _⟩,fun h => (h hi).elim⟩
    exact ⟨_,em,fun h => (hi h).elim,fun _ => rfl⟩)
  have inside (i) (ni : V.mem i V.omega) (hi : V.mem i I) :
      V.app E i = V.singleton (V.app f i) := by
    obtain ⟨z,iz,mem⟩ := (sel _ ni).1 hi
    rw [map_at mf iz]
    exact V.laws.ext _ _ fun y => (mem y).trans (Forcing.singleton_iff V.laws z y).symm
  have read (i y) (ni : V.mem i V.omega) (my : V.mem y (V.app E i)) :
      V.mem i I ∧ y = V.app f i := by
    by_cases hi : V.mem i I
    · rw [inside _ ni hi] at my
      exact ⟨hi,(Forcing.singleton_iff V.laws _ _).mp my⟩
    rw [(sel _ ni).2 hi] at my
    exact (V.laws.empty_spec _ my).elim
  refine ⟨E,map,?_,fun i ni => ⟨inside _ ni,(sel _ ni).2⟩⟩
  intro j nj i ij y yi yj
  obtain ⟨hi,ei⟩ := read _ _ (V.omega_ord.1 _ nj _ ij) yi
  obtain ⟨hj,ej⟩ := read _ _ nj yj
  exact not_self V _ (inj i j hi hj (ei.symm.trans ej) ▸ ij)

end
end IU11122
