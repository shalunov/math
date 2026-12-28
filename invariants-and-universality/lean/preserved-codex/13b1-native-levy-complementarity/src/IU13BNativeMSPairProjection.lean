import IU13BNativeMSModelCurry

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

inductive MSPairSide where
  | left | right

def MSPairSide.read (side : MSPairSide) (M : ZFCModel.{0}) (a b : M.obj) : M.obj :=
  match side with | .left => a | .right => b

theorem actual_pair_component_map {A B P I H : M.obj} (side : MSPairSide)
    (prod : M.Product A B P) (hm : M.Map H I P) :
    ∃ F, M.Map F I (side.read M A B) ∧
      ∀ i a b, M.mem i I → M.app H i = M.ordered a b →
        M.app F i = side.read M a b := by
  obtain ⟨R,r⟩ := M.relate I (side.read M A B) (M.env H)
    (fun q => ∃ x a b, M.atPair (q 2) (q 0) x ∧ x = M.ordered a b ∧ q 1 = side.read M a b)
    (by cases side <;> unfold MSPairSide.read <;> sets16410)
  change M.Rel I (side.read M A B) R (fun i v => ∃ x a b,
    M.atPair H i x ∧ x = M.ordered a b ∧ v = side.read M a b) at r
  obtain ⟨F,fm,p⟩ := select r (by
    intro i ii
    obtain ⟨a,b,ha,hb,h⟩ := (prod _).mp (hm.2 _ ii).1
    refine ⟨side.read M a b,?_,_,_,_,(hm.2 _ ii).2,h,rfl⟩
    cases side <;> assumption)
  refine ⟨F,fm,fun i a b ii h => ?_⟩
  obtain ⟨x,a',b',hx,h',v⟩ := p _ ii
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (h'.symm.trans ((map_at hm hx).symm.trans h))
  exact v

end IU13B1.Large
