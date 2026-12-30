import SharpActualEMHartogs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- For a sufficiently large ordinal, every relation covering the
ordinal by D-indexed fibers has a fiber too large to inject into L.
The fibers may overlap. All injection graphs and their selection are
sets of the ambient model. -/
theorem sharp_actual_em_large_fiber (V : ZFCModel.{0}) (D L : V.obj) :
    ∃ δ, V.Ordinal δ ∧ ∀ R, (∀ r, V.mem r δ → ∃ d, V.mem d D ∧ V.atPair R r d) →
      ∃ d X, V.mem d D ∧ (∀ r, V.mem r X ↔ V.mem r δ ∧ V.atPair R r d) ∧
        ¬ V.AtMost X L := by
  obtain ⟨P,prod⟩ := V.cartesian D L
  obtain ⟨δ,od,large⟩ := sharp_actual_em_hartogs V P
  refine ⟨δ,od,fun R cover => Classical.byContradiction fun no => ?_⟩
  obtain ⟨Q,graph⟩ := V.cartesian δ L
  obtain ⟨A,rel⟩ := V.relate D (V.power Q) (push δ (push R (V.env L)))
    (fun s => ∃ X, (∀ r, V.mem r X ↔ V.mem r (s 2) ∧ V.atPair (s 3) r (s 0)) ∧
      V.Map (s 1) X (s 4) ∧ V.InjOn (s 1) X) (by sets16410)
  change V.Rel D (V.power Q) A (fun d f => ∃ X,
    (∀ r, V.mem r X ↔ V.mem r δ ∧ V.atPair R r d) ∧ V.Map f X L ∧ V.InjOn f X) at rel
  obtain ⟨F,fm,read⟩ := select rel (fun d dd => by
    obtain ⟨X,fiber⟩ := V.cut δ (push R (V.env d))
      (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
    change ∀ r, V.mem r X ↔ V.mem r δ ∧ V.atPair R r d at fiber
    have small : V.AtMost X L := Classical.byContradiction fun bad => no ⟨d,X,dd,fiber,bad⟩
    obtain ⟨f,m,inj⟩ := small
    refine ⟨f,(V.laws.power_spec _ _).mpr ?_,X,fiber,m,inj⟩
    intro t tf
    obtain ⟨r,rx,rfl⟩ := m.1 _ tf
    exact (graph _).mpr ⟨_,_,((fiber r).mp rx).1,(m.2 _ rx).1,rfl⟩)
  obtain ⟨C,codes⟩ := V.relate δ P (V.env F)
    (fun s => ∃ d f y, V.atPair (s 2) d f ∧ V.atPair f (s 0) y ∧
      s 1 = V.ordered d y) (by int16410)
  change V.Rel δ P C (fun r p =>
    ∃ d f y, V.atPair F d f ∧ V.atPair f r y ∧ p = V.ordered d y) at codes
  apply large
  apply disjoint_codes codes
  · intro r rd
    obtain ⟨d,dd,hit⟩ := cover r rd
    obtain ⟨X,fiber,m,_⟩ := read d dd
    obtain ⟨yl,ry⟩ := m.2 _ ((fiber r).mpr ⟨rd,hit⟩)
    exact ⟨_,(prod _).mpr ⟨_,_,dd,yl,rfl⟩,_,_,_,(fm.2 _ dd).2,ry,rfl⟩
  · rintro r r' _ _ _ _ ⟨d,f,y,df,ry,rfl⟩ ⟨d',g,y',dg,ry',e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨X,_,m,inj⟩ := read _ (pair_domain fm df).1
    rw [← map_at fm df] at ry
    rw [← map_at fm dg] at ry'
    exact inj _ _ (pair_domain m ry).1 (pair_domain m ry').1
      ((map_at m ry).trans (map_at m ry').symm)

end IU13B2.Dyadic.InternalTree.Loom
