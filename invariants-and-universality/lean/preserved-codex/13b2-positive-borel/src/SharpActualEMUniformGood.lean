import SharpActualEMUniformCanonical
import SharpActualEMFrameGood
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {J : ∀ V : ZFCModel.{0}, V.obj → V.obj → V.obj → Prop}

private def emIncGraph (V : ZFCModel.{0}) (f d : V.obj) : Prop :=
  ∀ i j u v, V.mem i d → V.mem j d → V.mem i j →
    V.atPair f i u → V.atPair f j v → V.mem u v

private theorem emIncGraphExact {V : ZFCModel.{0}} {f d X : V.obj} (m : V.Map f d X) :
    emIncGraph V f d ↔
      ∀ i j, V.mem i d → V.mem j d → V.mem i j → V.mem (V.app f i) (V.app f j) := by
  constructor
  · exact fun h i j hi hj ij => h i j _ _ hi hj ij (m.2 _ hi).2 (m.2 _ hj).2
  · intro h i j u v hi hj ij iu jv
    rw [← map_at m iu,← map_at m jv]
    exact h i j hi hj ij

private theorem emIncGraphDef (f d : Nat) :
    sharpEMUniform (fun V s => emIncGraph V (s f) (s d)) := by
  unfold emIncGraph
  emUniformD

/-- The full ordinal block test, with no global bound on either of
the two ordinal variables and no class parameter in the formula. -/
theorem sharp_actual_em_uniform_blocks
    (jd : ∀ x w i : Nat, sharpEMUniform (fun V s => J V (s x) (s w) (s i)))
    (x w : Nat) :
    sharpEMUniform (fun V s => longBlocks V (J V (s x) (s w))) := by
  have test : sharpEMUniform (fun V s =>
      ∀ d k, V.Ordinal d → V.Ordinal k → ∃ F X, V.Map F d X ∧
        (∀ i u, V.mem i d → V.atPair F i u → J V (s x) (s w) u ∧ V.mem k u) ∧
        emIncGraph V F d) := by
    repeat first | apply jd | apply emIncGraphDef | apply sharpEMUniform.ordinal
                 | apply sharpEMUniform.graph | apply sharpEMUniform.atom
                 | apply sharpEMUniform.atPair | apply sharpEMUniform.both
                 | apply sharpEMUniform.imp | apply sharpEMUniform.some
                 | apply sharpEMUniform.every
  apply test.congr
  intro V s
  unfold longBlocks
  refine forall_congr' fun d => forall_congr' fun k => imp_congr_right fun _ =>
    imp_congr_right fun _ => exists_congr fun F => exists_congr fun X =>
      and_congr_right fun m => and_congr ?_ (emIncGraphExact m)
  constructor
  · exact fun h i hi => h i _ hi (m.2 _ hi).2
  · intro h i u hi iu
    rw [← map_at m iu]
    exact h i hi

private def emGraphVaries (V : ZFCModel.{0}) (A i n z t u v : V.obj) : Prop :=
  (u = v ∧ (u = A ∨ V.mem u i)) ∨
    ∃ k, V.mem k n ∧ V.atPair z k u ∧ V.atPair t k v

private theorem emGraphVariesDef (A i n z t u v : Nat) :
    sharpEMUniform (fun V s =>
      emGraphVaries V (s A) (s i) (s n) (s z) (s t) (s u) (s v)) := by
  unfold emGraphVaries
  emUniformD

private theorem emGraphVariesExact {V : ZFCModel.{0}} {U z t n : V.obj}
    (zm : V.Map z n U) (tm : V.Map t n U) (A i u v : V.obj) :
    emGraphVaries V A i n z t u v ↔ sharpEMFrameVaries V A i n z t u v := by
  unfold emGraphVaries sharpEMFrameVaries
  refine or_congr Iff.rfl (exists_congr fun k => and_congr_right fun kn => ?_)
  exact ⟨fun h => ⟨map_at zm h.1,map_at tm h.2⟩,
    fun ⟨a,b⟩ => ⟨a ▸ (zm.2 _ kn).2,b ▸ (tm.2 _ kn).2⟩⟩

private theorem emLaterDef
    (jd : ∀ x w i : Nat, sharpEMUniform (fun V s => J V (s x) (s w) (s i)))
    (U x w j i n z : Nat) :
    sharpEMUniform (fun V s => sharpEMFrameLater V (s U)
      (fun b => J V (s x) (s w) b ∧ V.mem b (s j)) (s i) (s n) (s z)) := by
  have test : sharpEMUniform (fun V s =>
      V.Map (s z) (s n) (s U) ∧
      (∀ k u, V.mem k (s n) → V.atPair (s z) k u →
        (J V (s x) (s w) u ∧ V.mem u (s j)) ∧ ¬ V.mem u (s i)) ∧ emIncGraph V (s z) (s n)) := by
    repeat first | apply jd | apply emIncGraphDef | apply sharpEMUniform.graph
                 | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
                 | apply sharpEMUniform.both | apply sharpEMUniform.neg
                 | apply sharpEMUniform.imp | apply sharpEMUniform.every
  apply test.congr
  intro V s
  unfold sharpEMFrameLater
  refine and_congr_right fun m => and_congr ?_ (emIncGraphExact m)
  constructor
  · exact fun h k kn => h k _ kn (m.2 _ kn).2
  · intro h k u kn ku
    rw [← map_at m ku]
    exact h k kn

/-- The ordinary test ranges over all internal lengths and all map
slots. Every evaluation of a function is read on its proved domain. -/
theorem sharp_actual_em_uniform_good
    (jd : ∀ x w i : Nat, sharpEMUniform (fun V s => J V (s x) (s w) (s i)))
    (A U C S x w j : Nat) :
    sharpEMUniform (fun V s => sharpEMFrameGood V (s A) (s U) (s C) (s S)
      (fun i => J V (s x) (s w) i ∧ V.mem i (s j))) := by
  have test : sharpEMUniform (fun V s =>
      ∃ o, o = V.omega ∧ ∀ i, J V (s x) (s w) i ∧ V.mem i (s j) →
        ∀ n, V.mem n o → ∀ z t,
          sharpEMFrameLater V (s U) (fun b => J V (s x) (s w) b ∧ V.mem b (s j)) i n z →
          sharpEMFrameLater V (s U) (fun b => J V (s x) (s w) b ∧ V.mem b (s j)) i n t →
          ∀ a b, V.Map a o (s U) → V.Map b o (s U) →
            (∀ p u v, V.mem p o → V.atPair a p u → V.atPair b p v →
              emGraphVaries V (s A) i n z t u v) →
            ∀ c, V.mem c (s C) → (V.atPair (s S) c a ↔ V.atPair (s S) c b)) := by
    repeat first | apply jd | apply sharpEMUniform.uni_em_ticket_omega_def
                 | apply emLaterDef jd | apply emGraphVariesDef | apply sharpEMUniform.graph
                 | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
                 | apply sharpEMUniform.both | apply sharpEMUniform.iff
                 | apply sharpEMUniform.imp | apply sharpEMUniform.some
                 | apply sharpEMUniform.every
  apply test.congr
  intro V s
  constructor
  · rintro ⟨_,rfl,h⟩ i hi n hn z t hz ht a b ma mb varies
    apply h i hi n hn z t hz ht a b ma mb
    intro p u v hp pu pv
    rw [← map_at ma pu,← map_at mb pv]
    exact (emGraphVariesExact hz.1 ht.1 _ _ _ _).mpr (varies p hp)
  · intro h
    refine ⟨V.omega,rfl,?_⟩
    intro i hi n hn z t hz ht a b ma mb varies
    apply h i hi n hn z t hz ht a b ma mb
    intro p hp
    exact (emGraphVariesExact hz.1 ht.1 _ _ _ _).mp
      (varies p _ _ hp (ma.2 _ hp).2 (mb.2 _ hp).2)

end IU13B2.Dyadic.InternalTree.Loom
