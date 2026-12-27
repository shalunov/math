import IU13BLBuild

/-! The two atomic tables are separated inside the ground, using
the actual equality and membership forcing formulas. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU13B1.SmallNames
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {θ H Y : M.obj}

def PairTest (M : ZFCModel.{0}) (R p x y : M.obj) (b : Prop) :=
  (b ∧ Bisim M R p x y) ∨ (¬b ∧ Belongs M R p x y)

theorem dPairTest (M : ZFCModel.{0}) (R p x y : ℕ) (b : Prop) :
    M.D (fun s => PairTest M (s R) (s p) (s x) (s y) b) := by
  unfold PairTest
  by_cases h : b
  · simp only [h,true_and,not_true_eq_false,false_and,or_false]
    exact dBisim M _ _ _ _
  · simp only [h,false_and,not_false_eq_true,true_and,false_or]
    exact dBelongs M _ _ _ _

theorem make_atom (f : FitsTables M C.carrier U X) (tu : Tuples M n W U)
    (tx : M.isTrans W) (r : CompleteRows C W S) (mi : M.mem i n) (mj : M.mem j n) (b : Prop) :
    ∃ A, M.mem A X ∧ AtomTable M C.edges S U i j A b := by
  obtain ⟨A,k⟩ := M.relate C.carrier U (push i (push j (M.env C.edges)))
    (fun s => ∃ x y, M.atPair (s 1) (s 2) x ∧ M.atPair (s 1) (s 3) y ∧
      PairTest M (s 4) (s 0) x y b)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some
        exact (ZFCModel.D.atPair M 3 7 1).both ((ZFCModel.D.atPair M 3 8 0).both (dPairTest M 9 2 1 0 b)))
  change M.Rel C.carrier U A (fun p s => ∃ x y, M.atPair s i x ∧ M.atPair s j y ∧
    PairTest M C.edges p x y b) at k
  refine ⟨_,f _ k.1,fun p s a hs => ?_⟩
  have m := tu.1 _ hs
  have v := (diag C).mp a
  have x := m.2 _ mi
  have y := m.2 _ mj
  rw [k.2 _ _ ((C.valid _).mpr v) hs,r.bisim tx v x.1 y.1,hasChild_iff C tx r v x.1 y.1]
  constructor
  · rintro ⟨u,z,t,q,h⟩
    rwa [map_at m t,map_at m q]
  · exact fun h => ⟨_,_,x.2,y.2,h⟩

end IU13B1.Large.Lift
