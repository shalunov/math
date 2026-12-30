import FirstJump.Transfer.Tape

/-! Interfaces for ordinary rational names and the real-valued binary sum. -/
namespace FirstJump.Transfer
open Set Filter
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Topology
noncomputable section
local notation "R" => ActualTotalRecursiveIn

theorem scalar_sum (z : Tape) :
    scalar z = ∑' n, ((z n).toNat : ℝ) * ((2:ℝ)^(n+1))⁻¹ := by
  change Real.ofDigits (RR.Binary.digits z) = _
  unfold Real.ofDigits
  apply tsum_congr
  intro n
  simp only [Real.ofDigitsTerm,Nat.cast_ofNat]
  rfl

/-- Signed rational approximations can be clipped at zero before applying
the program-level result. Arbitrary positive denominators are allowed. -/
theorem leftCE_iff_signed (y z : Tape) :
    LeftCE y z ↔ ∃ p m d : ℕ → ℕ,
      R (tapeOracle y) p ∧ R (tapeOracle y) m ∧ R (tapeOracle y) d ∧ (∀ i, 0 < d i) ∧
      Monotone (fun i => ((p i:ℝ) - m i) / d i) ∧
      Tendsto (fun i => ((p i:ℝ) - m i) / d i) atTop (𝓝 (scalar z)) := by
  constructor
  · rintro ⟨a,⟨p,d,rp,rd,h,e⟩,u,t⟩
    refine ⟨p,fun _ => 0,d,rp,.zero,rd,h,?_⟩
    simp only [Nat.cast_zero,sub_zero,← e]
    exact ⟨u,t⟩
  · rintro ⟨p,m,d,rp,rm,rd,h,u,t⟩
    let f (i : ℕ) := ((p i:ℝ) - m i) / d i
    have rc : RC (tapeOracle y) (fun i => max (f i) 0) := by
      apply (((RC.nat rp).div (RC.nat rd)).cut ((RC.nat rm).div (RC.nat rd))).congr
      intro i
      unfold f
      rw [sub_div]
    refine ⟨_,rc,fun i j hij => max_le_max (u hij) le_rfl,?_⟩
    simpa only [max_eq_left (binary.range z).1] using
      t.max (tendsto_const_nhds (x:=(0:ℝ)))

theorem leftCE_of_codes {y z : Tape} (u : ℕ → ℕ) (r : R (tapeOracle y) u)
    (m : Monotone (fun i => rat (u i)))
    (t : Tendsto (fun i => rat (u i)) atTop (𝓝 (scalar z))) :
    LeftCE y z := ⟨_,RC.code r,m,t⟩

theorem leftCE_of_prefixes {y z : Tape} {u d : ℕ → ℕ}
    (ru : R (tapeOracle y) u) (rd : R (tapeOracle y) d)
    (m : Monotone (fun i => (RR.Binary.num (u i).testBit (d i):ℝ) / 2^(d i)))
    (t : Tendsto (fun i => (RR.Binary.num (u i).testBit (d i):ℝ) / 2^(d i))
      atTop (𝓝 (scalar z))) :
    LeftCE y z := ⟨_,read_lo ru rd,m,t⟩

end
end FirstJump.Transfer
