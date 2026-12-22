module
public import CapsuleGrammar14
public import CharbonnelSortKit14
@[expose] public section
noncomputable section
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
theorem positive_sortKit : Charbonnel.Cell14.SortKit (fun _ S=>Positive S) where
  ops := positive_ops
  alg := fun h=>Positive.alg h 0
  cl := Positive.close
  envelope := Positive.frontierCover
  cap := Positive.fibres
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
