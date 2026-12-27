import IU13BLExistential

/-! Atomic semantics in the actual labelled extension. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {G : Set M.obj} (g : Generic P G)
    {Q : IU11121.Forcing.Order M.toSets} (L : Presentation Q)
    {Z : Set M.obj} (z : Generic Q Z)
    {T Y K F V D' : (extension L z).obj}
    {θ H J r k : M.obj}

include g in
theorem atom_meaning (tf : Trace (base L z) G T) (u : Tuples M n W U) (tx : M.isTrans W)
    (c : CompleteRows C W S) (mi : M.mem i n) (mj : M.mem j n)
    {b : Prop} (a : AtomTable M C.edges S U i j A b)
    (r : atom (extension L z) F K (check L z i) (check L z j) b) :
    Interprets (base L z) G T n U F A K := by
  let e := base L z
  refine ⟨fun _ h => ((r _).mp h).1,fun s t hs ht w => ?_⟩
  have x := ((u.1 _ hs).2 _ mi).1
  have y := ((u.1 _ hs).2 _ mj).1
  have t' := trans_image e tx
  have v := interpreted L z C g tf tx x y
    ((val_iff t' ((e.mem _ _).mpr x)).mpr (w i mi))
    ((val_iff t' ((e.mem _ _).mpr y)).mpr (w j mj))
  rw [r,and_iff_right ht]
  change (b ∧ (extension L z).app t (e.j i) = (extension L z).app t (e.j j) ∨
    ¬b ∧ (extension L z).mem ((extension L z).app t (e.j i)) ((extension L z).app t (e.j j))) ↔ _
  rw [v.1,v.2]
  by_cases h : b
  · simp only [h,true_and,not_true_eq_false,false_and,or_false]
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    have q := g.valid _ hp
    rw [a _ _ ((diag C).mpr q) hs,c.bisim tx q x y]
    simp only [h,true_and,not_true_eq_false,false_and,or_false]
  · simp only [h,false_and,not_false_eq_true,true_and,false_or]
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    have q := g.valid _ hp
    rw [a _ _ ((diag C).mpr q) hs,hasChild_iff C tx c q x y]
    simp only [h,false_and,not_false_eq_true,true_and,false_or]

end IU13B1.Large.Lift
