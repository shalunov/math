import Results
open CubeRoot
def data : Rows ℚ 4 := [({0,2}, 0), ({1,2,3}, 0), ({1,2,3},0)]
def sample : Rows ℚ 4 := [({0}, 9/100), ({1,3}, 37/7), ({1,3}, 37/7), (∅,0)]
#eval (Bits.input sample).length
#eval (Bits.read (Bits.input sample)).2.map (fun e => (e.1.card, e.2))
#eval (Run.bitProgram (Bits.input data)).1
#eval (Run.bitProgram (Bits.input ([] : Rows ℚ 7))).1
