import IU641Whole

#check @IU641.printed_CM203_arity_6_4_1
#check @IU641.ordered_CM203_arity_6_4_1
#check @IU641.FO.Trio.realize
#check @IU641.FO.TailLift.continuous_copy
#check @IU641.FO.Bands.marked_thinning
#check @IU641.FO.fixedQ
#check @IU641.FO.coordinate_bijection
#check @IU641.FO.x1_CM203
#check @IU641.FO.x3_CM203
#print IU823FO.Model
#print IU823FO.AD
#print IU823FO.Wins
#print IU823FO.Inside
#print IU823FO.pairPlay
#print IU641.FO.CM203
#print IU641.FO.cantor
#print IU641.FO.grid
#print IU641.FO.space
#print IU641.FO.over
#print IU641.FO.X1
#print IU641.FO.X3
#print IU641.FO.Q
#print IU641.FO.E0
#print IU641.FO.E1
#print IU641.FO.E3
#print IU641.FO.cls1
#print IU641.FO.cls3
#print IU641.FO.GraphOn
#print IU641.FO.Bijection
#print IU641.FO.Full
#print IU641.FO.FixedJ
#print IU641.FO.Colors
#print IU641.FO.Three
#print IU641.FO.triples
#print IU641.FO.Unary
#print IU641.FO.Binary
#print IU641.FO.Threshold3
#print IU641.FO.NoLower
#print IU641.FO.OrderedWitness
#print IU641.FO.InjectiveTriple
#print IU641.FO.t1
#print IU641.FO.t2
#print IU641.FO.t3

open IU641.FO
universe u
example (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) :
    (∃ J, FixedJ M (X1 M) J) ∧ (∃ J, FixedJ M (X3 M) J) ∧
      Unary M (X3 M) ∧ Binary M (X3 M) ∧ Threshold3 M (X3 M) :=
  IU641.printed_CM203_arity_6_4_1 M ad
