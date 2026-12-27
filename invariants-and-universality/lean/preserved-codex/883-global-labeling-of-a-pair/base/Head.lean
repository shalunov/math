import IU883Obstruction
open IU883 IU823FO
universe u
#check (IU883.internal_obstruction_and_carrier_8_8_3 :
    ∀ M : Model.{u}, AD M →
      ∃ G L R c b, Carrier M G L R c b ∧ AllEvents M ∧ PairObstruction M ∧ AtCarrier M G R)
#print IU883.Carrier
#print IU882.Coded
#print IU882.Reduces
#print IU883.ClosedRange
#print IU883.CompactRange
#print IU883.AllEvents
#print IU883.PairObstruction
#print IU883.AtCarrier
#print IU883.testPoint
#print IU883.actOn
#print IU883.value
#print IU823FO.AD
#print IU882.E0
