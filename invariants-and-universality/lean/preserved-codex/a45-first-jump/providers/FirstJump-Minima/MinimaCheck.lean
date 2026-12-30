import FirstJump.Minima

open Set MeasureTheory Filter
open scoped Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open FirstJump.Minima

namespace FirstJump.MinimaCheck

theorem producer (y : Tape) :
    ∃ m : Tape, MartinLofRelative y m ∧
      (∃ K : Set Tape, (∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) f ∧
        Kᶜ = oracleEnumeratedLevel f 0) ∧ m ∈ K ∧
        ∀ z ∈ K, ∀ n, (∀ i < n, m i = z i) → m n ≤ z n) ∧
      (∃ a : ℕ → ℕ, ActualTotalRecursiveIn (tapeOracle y) a ∧ a 0 = 0 ∧
        Monotone (fun s => (a s : ℝ) / 2^s) ∧
        Tendsto (fun s => (a s : ℝ) / 2^s) atTop (𝓝 (RR.Binary.number m).val)) ∧
      actualDegree (join (y,m)) = actualDegree (jumpTape y) := by
  obtain ⟨m,h⟩ := exists_randomMinimum y
  exact ⟨m,h.1,h.2,h.leftCE,h.jump⟩

theorem both_orders (y r s : Tape) :
    (MartinLofRelative y (join (r,s)) ↔
       MartinLofRelative y r ∧ MartinLofRelative (join (y,r)) s) ∧
    (MartinLofRelative y (join (r,s)) ↔
       MartinLofRelative y s ∧ MartinLofRelative (join (y,s)) r) :=
  ⟨vanLambalgen,vanLambalgen_rev⟩

theorem forward (F : Tape → Tape)
    (d : ∃ b, ∀ y, ActualTuringLe b y → ActualTuringLe y (F y)) :
    ((∃ b, ∀ y, ActualTuringLe b y → ActualTuringLe (jumpTape y) (F y)) →
      ∀ b, ∃ y, ActualTuringLe b y ∧ ∃ r, MartinLofRelative y r ∧
        ActualTuringLe r (jumpTape y) ∧ ActualTuringLe r (F y)) ∧
    ((∀ b, ∃ y, ActualTuringLe b y ∧ ∃ r, MartinLofRelative y r ∧
        ActualTuringLe r (jumpTape y) ∧ ActualTuringLe r (F y)) →
      ∀ b, ∃ y, ActualTuringLe b y ∧ ∃ w, ActualTuringLe w (jumpTape y) ∧
        ActualTuringLe w (F y) ∧ ¬ ∃ z, MartinLofRelative (join (y,w)) z ∧
          ActualTuringLe w (join (y,z))) ∧
    ((∀ b, ∃ y, ActualTuringLe b y ∧ ∃ w, ActualTuringLe w (jumpTape y) ∧
        ActualTuringLe w (F y) ∧ ¬ ∃ z, MartinLofRelative (join (y,w)) z ∧
          ActualTuringLe w (join (y,z))) →
      ∀ b, ∃ y, ActualTuringLe b y ∧ ∃ m, MartinLofRelative y m ∧ LeftCE y m ∧
        ∃ V W : ℕ → Set Tape,
          (∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle (F y)) f ∧
            ∀ n, V n = oracleEnumeratedLevel f n) ∧
          (∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle (jumpTape y)) g ∧
            ∀ n, W n = oracleEnumeratedLevel g n) ∧
          ∀ n, m ∈ V n ∧ fairHaar (V n \ W n) = 0 ∧
            fairHaar (W n) ≤ ((2 : ℝ≥0∞)⁻¹)^(n+1)) :=
  ⟨i_to_ii (F:=F),ii_to_iii (F:=F),iii_to_iv (F:=F) d⟩

/-- Check the degree version with explicit computable rational sequences. -/
theorem forward_degrees (H : ActualDegrees → ActualDegrees)
    (d : RR.Cone (RR.At H ActualTuringLe)) :
    (RR.Cone (RR.At H (fun y v => ActualTuringLe (jumpTape y) v)) →
      Cofinal (RR.At H CommonRandom)) ∧
    (Cofinal (RR.At H CommonRandom) → Cofinal (RR.At H NonBase)) ∧
    (Cofinal (RR.At H NonBase) → Cofinal (RR.At H (fun y v =>
      ∃ m, MartinLofRelative y m ∧
        (∃ a b : ℕ → ℕ, ActualTotalRecursiveIn (tapeOracle y) a ∧
          ActualTotalRecursiveIn (tapeOracle y) b ∧ a 0 = 0 ∧
          (∀ s, 0 < b s) ∧ Monotone (fun s => (a s : ℚ) / b s) ∧
          Tendsto (fun s => (((a s : ℚ) / b s : ℚ) : ℝ)) atTop
            (𝓝 (RR.Binary.number m).val)) ∧ TwoTests y v m))) := by
  refine ⟨degree_i_to_ii,degree_ii_to_iii,?_⟩
  intro h z
  obtain ⟨y,hy,v,hv,m,r,c,t⟩ := degree_iii_to_iv d h z
  exact ⟨y,hy,v,hv,m,r,c.rationals,t⟩

#print axioms forward_degrees
#print axioms producer
#print axioms both_orders
#print axioms forward
#print axioms FirstJump.Minima.RandomMinimum.jump
#print axioms FirstJump.Minima.EffectivelyClosed.positive
#print axioms FirstJump.Minima.EffectivelyClosed.singleton
#print axioms FirstJump.Minima.ae_random

end FirstJump.MinimaCheck
