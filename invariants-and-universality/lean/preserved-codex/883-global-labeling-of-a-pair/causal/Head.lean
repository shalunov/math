import IU883PrefixDock
open IU823FO IU882 IU883 IU883.Causal
universe u
#check (IU883.Causal.prefix_transducer_and_docking :
    ∀ M : Model.{u}, AD M →
    Laws M ∧ ∃ T F D E I c d e, Tables M T F D E I c d e ∧
      ∃ G L R g l, Carrier M G L R g l ∧ AllEvents M ∧ PairObstruction M ∧ AtCarrier M G R ∧
        Dock M T F D E G L R ∧ Misses M T G R)
#check IU883.internal_obstruction_and_carrier_8_8_3
#print IU883.Causal.prefix_transducer_and_docking
#check IU883.Causal.tables
#check IU883.Causal.laws
#check IU883.Causal.resync
#check IU883.Causal.propagate
#check IU883.Causal.dock
#print IU883.Causal.Laws
#print IU883.Causal.Clear
#print IU883.Causal.LastAt
#print IU883.Causal.History
#print IU883.Causal.flag
#print IU883.Causal.tick
#print IU883.Causal.memory
#print IU883.Causal.emit
#print IU883.Causal.payload
#print IU883.Causal.encode
#print IU883.Causal.SamePair
#print IU883.Causal.recover
#print IU883.Causal.advance
#print IU883.Causal.backStep
#print IU883.Causal.backState
#print IU883.Causal.headBit
#print IU883.Causal.otherBit
#print IU883.Causal.rowZero
#print IU883.Causal.rowOne
#print IU883.Causal.Rows
#print IU883.Causal.Normal
#print IU883.Causal.Tables
#print IU883.Causal.Exact
#print IU883.Causal.GraphCode
#print IU883.Causal.Stream
#print IU883.Causal.Realization
#print IU883.Causal.Composite
#print IU883.Causal.Dock
#print IU883.Causal.ReadPair
#print IU883.Causal.Misses
#print IU883.testPoint
#print IU883.Carrier
#print IU882.Coded
#print IU882.E0
#print IU823FO.AD
