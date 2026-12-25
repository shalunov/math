import IU1853Arity
import IU1853PlanLimit
import IU1853SectionLift

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- §3.2, d to d+1. The same induction hypothesis supplies both
the normalized read and the finite test on the sampled front.
The additional factor is precisely the coordinate indexed by none. -/
theorem oneHD_step (ι : Type) [Finite ι] [Nonempty ι] (ih : OneHD ι) :
    OneHD (Option ι) := by
  intro s hs h0 Q hno
  let P := fun (z : ι → BinNode) (y : BinNode) => glue z y ∈ Q
  obtain ⟨R,hp⟩ := normalized_route ih hs h0 P
  exact dense_glue (lift_normalized ih hs h0 (no_avoid_glue hno) R hp)

/-- Asymmetric first split on all rooted sequences of binary levels. -/
theorem oneHD_all (ι : Type) [Finite ι] [Nonempty ι] : OneHD ι :=
  oneHD_induction oneHD_step ι

/-- Theorem 3.6 for the full product on the actual gapped tree. -/
theorem sampled_hdhl (ι : Type) [Finite ι] [Nonempty ι]
    {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0) : HDHL ι s :=
  hdhl_of_oneHD (oneHD_all ι) hs h0

/-- The uniform finite bound used on p. 56 in every finite positive arity. -/
theorem sampled_finite_split (ι : Type) [Finite ι] [Nonempty ι]
    {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0) :
    ∃ l ≥ 2, FiniteSplit ι s l :=
  finite_split_of_oneHD hs h0 (oneHD_all ι)

#print axioms oneHD_step
#print axioms oneHD_all
#print axioms sampled_hdhl
#print axioms sampled_finite_split

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
