/- Two notation-only aliases required by the unmodified Steifer modules in the 9.4.16
   monograph lane. Use Mathlib's RecursiveIn throughout, without the historical local
   copies of the PFun, Nat.rfind, and Nat.RecursiveIn definitions. -/
import Mathlib.Computability.TuringDegree

abbrev InvariantsUniversality.SmoothFiber9416.JumpCode.Tape := ℕ → Bool
abbrev InvariantsUniversality.JPCube.Cantor := ℕ → Bool
