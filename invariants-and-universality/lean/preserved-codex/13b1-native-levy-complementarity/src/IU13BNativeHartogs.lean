import Iteration16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.Native
variable {V : ZFCModel.{0}}

theorem cantor_diagonal_map {A a r f : V.obj} (rMap : V.Map r (V.power A) a)
    (rInj : V.InjOn r (V.power A)) (fMap : V.Map f a A) (fInj : V.InjOn f a) : False := by
  obtain ⟨D,rd⟩ := V.cut A (push r (V.env f))
    (fun s => ∃ y i, V.atPair (s 1) y i ∧ V.atPair (s 2) i (s 0) ∧ ¬ V.mem (s 0) y)
    (D.some (D.some ((D.atPair V 3 1 0).both
      ((D.atPair V 4 0 2).both ((D.atom V 2 1).neg)))))
  change ∀ x, V.mem x D ↔ V.mem x A ∧
    ∃ y i, V.atPair r y i ∧ V.atPair f i x ∧ ¬ V.mem x y at rd
  have dP : V.mem D (V.power A) := (V.laws.power_spec _ _).mpr (fun x h => ((rd x).mp h).1)
  let i := V.app r D
  have ri : V.atPair r D i := (rMap.2 _ dP).2
  have ia : V.mem i a := (rMap.2 _ dP).1
  let x := V.app f i
  have fx : V.atPair f i x := (fMap.2 _ ia).2
  have xa : V.mem x A := (fMap.2 _ ia).1
  have contradiction : V.mem x D ↔ ¬ V.mem x D := by
    constructor
    · intro h
      obtain ⟨_,y,j,ry,fj,out⟩ := (rd _).mp h
      have ji := fInj _ _ (pair_domain fMap fj).1 ia (map_at fMap fj)
      subst j
      have yd := rInj _ _ (pair_domain rMap ry).1 dP (map_at rMap ry)
      exact yd ▸ out
    · intro h
      exact (rd _).mpr ⟨xa,D,i,ri,fx,h⟩
  exact (contradiction.mp (contradiction.mpr (fun h => contradiction.mp h h)))
    (contradiction.mpr (fun h => contradiction.mp h h))

/-- Internal Cantor/Hartogs upper bound. The ordinal is returned in the
original membership model, so this does not use an external cardinal. -/
theorem ordinal_not_injects (V : ZFCModel.{0}) (A : V.obj) :
    ∃ a, V.Ordinal a ∧ ∀ f, V.Map f a A → ¬ V.InjOn f a := by
  obtain ⟨a,oa,r,rMap,rInj,_⟩ := V.laws.choice (V.power A)
  exact ⟨a,oa,fun _ fm fi => cantor_diagonal_map rMap rInj fm fi⟩

theorem ordinal_not_injects_into_power (V : ZFCModel.{0}) (A : V.obj) :
    ∃ a, V.Ordinal a ∧ ∀ f, V.Map f a (V.power A) → ¬ V.InjOn f a :=
  ordinal_not_injects V (V.power A)
end IU13B1.Native
