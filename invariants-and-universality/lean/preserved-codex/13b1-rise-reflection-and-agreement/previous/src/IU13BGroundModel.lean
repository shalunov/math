import IU13BGroundCardinals

namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}}
set_option maxHeartbeats 1300000

def MeasureRel (M : ZFCModel.{0}) (k U : M.obj) :=
  (∃ X, M.mem X U) ∧
  (∀ X, M.mem X U → M.sub X k) ∧
  (∀ X, M.mem X U → ∀ x, ∃ y, M.mem y X ∧ y ≠ x) ∧
  (∀ X Y, M.mem X U → M.mem Y U → ∃ Z, M.mem Z U ∧ M.sub Z X ∧ M.sub Z Y) ∧
  (∀ X Y, M.mem X U → M.sub X Y → M.sub Y k → M.mem Y U) ∧
  (∀ X, M.sub X k → M.mem X U ∨ ∃ Y, M.mem Y U ∧ ∀ x, M.mem x Y → ¬M.mem x X) ∧
  (∀ d f, M.mem d k → M.Map f d U →
    ∃ Y, M.mem Y U ∧ ∀ i, M.mem i d → ∃ X, M.atPair f i X ∧ M.sub Y X)

theorem measure_iff (k U : M.obj) : MeasureRel M k U ↔ Ultra M k U := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    refine ⟨⟨a,b,c,d⟩,e,f,?_⟩
    intro j u hj m
    obtain ⟨Y,q,t⟩ := g j u hj m
    refine ⟨Y,q,fun i hi => ?_⟩
    obtain ⟨X,h,s⟩ := t i hi
    rwa [map_at m h]
  intro t
  refine ⟨t.nonempty,t.sets,t.free,t.inter,t.up,t.decide,?_⟩
  intro j u hj m
  obtain ⟨Y,q,h⟩ := t.complete j u hj m
  exact ⟨Y,q,fun i hi => ⟨_,(m.2 i hi).2,h i hi⟩⟩

theorem bMeasure (M : ZFCModel.{0}) (k U : ℕ) :
    Both M (fun s => MeasureRel M (s k) (s U))
      (fun s => MeasureRel (hull M) (s k) (s U)) := by
  unfold MeasureRel
  b1hull


def PremiseRel (M : ZFCModel.{0}) (o : M.obj) :=
  ∃ δ k, WoodRel M o δ ∧ M.mem δ k ∧ M.Card k ∧ M.mem o k ∧ ∃ U, MeasureRel M k U

theorem premise_iff (M : ZFCModel.{0}) : PremiseRel M M.omega ↔ Premise M := by
  simp only [PremiseRel,Premise,Large.Measurable,measure_iff,wood_iff]

theorem bPremise (M : ZFCModel.{0}) (o : ℕ) :
    Both M (fun s => PremiseRel M (s o))
      (fun s => PremiseRel (hull M) (s o)) := by
  unfold PremiseRel
  repeat first | apply bWood | apply bMeasure | apply Both.atom | apply Both.cardinal |
    apply Both.conj | apply Both.some


theorem hull_premise (M : ZFCModel.{0}) : Premise M ↔ Premise (hull M) :=
  (premise_iff M).symm.trans (((bPremise M 0).2 (fun _ => (hull M).omega)).trans
    (premise_iff (hull M)))

theorem countable_premise (h : IU16410.Consistent Premise) :
    ∃ M : ZFCModel.{0}, Countable M.obj ∧ Premise M := by
  obtain ⟨A,a⟩ := h
  exact ⟨hull A, Set.countable_range (fun c => IU11121.Hull.run A.toSets c 0),
    (hull_premise A).mp a⟩

open IU11121.Forcing IU11121.Extension
theorem small_ground (h : IU16410.Consistent Premise) :
    ∃ (M : ZFCModel.{0}) (δ k : M.obj), Countable M.obj ∧ Woodin M δ ∧ M.mem δ k ∧
      Large.Measurable M k ∧
      ∀ (P : IU11121.Forcing.Order M.toSets) (A : Presentation P), Large.Small M δ A.carrier →
        ∀ p, P.valid p → ∃ G, ∃ g : Generic P G, p ∈ G ∧
          Countable (extension A g).obj ∧
          Woodin (extension A g) (check A g δ) ∧
          (extension A g).mem (check A g δ) (check A g k) ∧
          Large.Measurable (extension A g) (check A g k) := by
  obtain ⟨N,c,d,k,w,l,u⟩ := countable_premise h
  refine ⟨N,d,k,c,w,l,u,?_⟩
  intro P A s p a
  obtain ⟨G,g,q⟩ := generate P a
  refine ⟨G,g,q,?_,SmallNames.small_extension_full A g w l u s⟩
  exact extension_countable A g

end IU13B1.Ground
