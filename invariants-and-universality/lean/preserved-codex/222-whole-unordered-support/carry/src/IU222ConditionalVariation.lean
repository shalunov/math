import IU222ConditionalSums
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
    {J : N M → Real M → N M}

def stepSquare (J : N M → Real M → N M) (n : N M) (r : Real M) :=
  square (gap (J n r) (J (S n) r))

theorem stepSquareD (u : Indices M J) : Indices M (stepSquare J) :=
  fun j r =>
    let g := gapD (u j r) (u j.s r)
    weightedD g g

/-- At time j use the observation and the first o + dj input bits.
For each threshold below b² take the lower grid numerator at scale
a of the conditional probability that the j-th squared jump exceeds
this threshold. Sum before looking at the next digit. -/
def conditionalVariation (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i o d b a n : N M) :=
  tally (predictable P X Y (stepSquare (digitRanks P X Y T i b o d)) o d a (square b)) n

theorem variationD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i o d b a : N M) :
    Indices M (conditionalVariation P X Y T i o d b a) :=
  tallyD (predictableD p x y (stepSquareD (digitRanksD p x y t i b o d)) o d a (square b))

/-- An all-depth conditional square bound, without assuming a measure
object or a martingale theorem. Divide by a b² for positive scales.
The estimate includes every internally finite length and precision. -/
theorem conditional_variation_tail (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) (i o d b a n c : N M) :
    MassLE (fun r => P r ∧ c ≤ conditionalVariation P X Y T i o d b a n r)
      P c (weighted a (plus (square b) (weighted n (plus b b)))) := by
  let J := digitRanks P X Y T i b o d
  have g : Indices M J := digitRanksD p x y t i b o d
  have l : ∀ i r, J i r ≤ b := fun _ r => (rank_spec p x y t i b _ r).2
  have h : ∀ j r, stepSquare J j r ≤ square b := by
    intro j r
    have z := gap_le (l j r) (l (S j) r)
    exact rectangle z z
  let K := predictable P X Y (stepSquare J) o d a (square b)
  have v : Indices M K := predictableD p x y (stepSquareD g) o d a (square b)
  have w : IndexD M (tally K n) := fun r => tallyD v (Num.const _) r
  have f := layer_markov ad p w (tally_bound v
    (predictable_le p x y (stepSquareD g) o d a (square b)) n) c
  have m := conditional_cost ad p x y (stepSquareD g) h o d a n
  have s := energy_ceiling ad p g l (digit_energy ad p x y t i b o d n)
  have e := (f.trans m).trans (s.scale a)
  obtain ⟨z,u⟩ := e
  apply massLE_of_error (fun r => (p r).and ((Num.const _).le (w r))) p z
  intro k
  rw [wt_assoc]
  exact u k

end IU222FO.Decode
