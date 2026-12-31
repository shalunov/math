import RKApplications.Question4
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open InvariantsUniversality.InvariantChoice.LutzSiskind

#print FullHistoryNaturalAD
#print Degree
#print DegreeMap
#print StrictRudinKeisler
#check martin_mem
#check printed_cone_dichotomy_8_1_1
#print axioms printed_cone_dichotomy_8_1_1
#check question4_maps
#check question4
#print axioms question4_maps
#print axioms question4

example (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree) (F G : Degree → Degree) :
    let M := martin (actualConeGames_of_fullHistoryAD ad)
    M.map F = W → W.map G = M → W = M :=
  question4_maps ad W F G
