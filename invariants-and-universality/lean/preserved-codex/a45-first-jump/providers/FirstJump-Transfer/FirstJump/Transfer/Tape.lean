import FirstJump.Transfer.Dyadic
import FirstJump.Transfer.Rational
import RR.Binary
import RR.Prediction

namespace FirstJump.Transfer
open Set MeasureTheory Filter Encodable
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Enum
open RR.Binary (num)
open scoped ENNReal Topology Classical
noncomputable section
local notation "R" => ActualTotalRecursiveIn

abbrev scalar (y : Tape) : ℝ := (RR.Binary.number y).val

theorem binary : PrefixData scalar num := by
  refine ⟨fun y => (RR.Binary.number y).property,?_,RR.Binary.bounds,fun y => rfl,
    fun y n => rfl,fun y n => ?_⟩
  · have h : Continuous scalar := Real.continuous_ofDigits.comp
      (continuous_pi fun j => (continuous_of_discreteTopology (f:=RR.Binary.bit)).comp
        (continuous_apply j))
    exact h.measurable
  · rw [← rawCylinder_at,word_mass,prefix_length]

variable {O : Set (ℕ →. ℕ)} {m n : ℕ → ℕ} {y z : Tape}

/-- Uniformly enumerated levels, with exactly the monograph program type. -/
def Levels (y : Tape) (U : ℕ → Set Tape) :=
  ∃ p : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) p ∧ ∀ n, oracleEnumeratedLevel p n = U n

theorem Levels.opened {U : ℕ → Set Tape} (h : Levels y U) (n : ℕ) : IsOpen (U n) := by
  obtain ⟨p,_,e⟩ := h
  rw [← e]
  exact oracleEnumeratedLevel_open _ _

theorem Levels.miss {U : ℕ → Set Tape} (h : Levels y U) (hz : MartinLofRelative y z)
    (cost : ∀ n, fairHaar (U n) ≤ fairTestBudget n) : ∃ n, z ∉ U n := by
  obtain ⟨p,hp,e⟩ := h
  simp_rw [← e] at cost ⊢
  exact hz p hp cost

theorem read_num (hm : R O m) (hn : R O n) :
    R O (fun i => num (m i).testBit (n i)) :=
  loop (fun i j => num i.testBit j)
    (fun i j v => 2*v + tapeNat i.testBit j) .zero
    (.sum (product (.const 2) (projR .right)) (digit_r .left (projL .right)))
    (fun _ _ => rfl) hm hn

theorem read_lo (hm : R O m) (hn : R O n) :
    RC O (fun i => lo num (m i).testBit (n i)) :=
  (RC.nat (read_num hm hn)).div (RC.pow2 hn)

theorem read_hi (hm : R O m) (hn : R O n) :
    RC O (fun i => hi num (m i).testBit (n i)) :=
  ((RC.nat (read_num hm hn)).add RC.one).div (RC.pow2 hn)

/-- Rational interval names. The displayed pair codes one index per level.
Negative lower endpoints are allowed as differences of two names. -/
def Intervals (y : Tape) (U : ℕ → Set ℝ) :=
  ∃ (P : ℕ → Prop) (L D H : ℕ → ℝ), Semi (tapeOracle y) P ∧
    RC (tapeOracle y) L ∧ RC (tapeOracle y) D ∧ RC (tapeOracle y) H ∧
    ∀ n t, t ∈ U n ↔ ∃ i, P (Nat.pair n i) ∧
      t ∈ Ioo (L (Nat.pair n i) - D (Nat.pair n i)) (H (Nat.pair n i))

theorem Intervals.pull {U : ℕ → Set ℝ} (h : Intervals y U) :
    Levels y (fun n => scalar ⁻¹' U n) := by
  obtain ⟨P,L,D,H,hp,hl,hd,hh,e⟩ := h
  let A (p : ℕ) := Nat.pair p.unpair.1 p.unpair.2.unpair.1
  let B (p : ℕ) := p.unpair.2.unpair.2.unpair.1
  let C (p : ℕ) := p.unpair.2.unpair.2.unpair.2
  have a : R (tapeOracle y) A := .pair .left (projL .right)
  have b : R (tapeOracle y) B := projL (projR .right)
  have c : R (tapeOracle y) C := projR (projR .right)
  have s := (hp.sub a).and (semi_check (((hl.reindex a).compare
    ((read_lo c b).add (hd.reindex a))).and ((read_hi c b).compare (hh.reindex a))))
  obtain ⟨p,r,w⟩ := RR.Prediction.guard s (prefix_r c b)
  refine ⟨p,r,fun n => ?_⟩
  ext z
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,w,A,B,C,Nat.unpair_pair,
    encode_injective.eq_iff,mem_preimage,e]
  constructor
  · rintro ⟨i,u,⟨⟨a1,l,t⟩,rfl⟩,hz⟩
    rw [rawCylinder_at] at hz
    have eq := binary.eq_iff.mpr hz
    refine ⟨i.unpair.1,a1,binary.inside_exact.mpr ⟨i.unpair.2.unpair.1,?_⟩⟩
    unfold lo hi at *
    rw [eq]
    exact ⟨sub_lt_iff_lt_add.mpr l,t⟩
  · rintro ⟨i,ht,hs⟩
    obtain ⟨k,l,t⟩ := binary.inside_exact.mp hs
    obtain ⟨m,_,hm⟩ := bit_cover z k
    have eq := RR.Binary.num_eq hm
    refine ⟨Nat.pair i (Nat.pair k m),tapePrefix m.testBit k,?_⟩
    simp only [Nat.unpair_pair,rawCylinder_at,lo,hi,eq]
    exact ⟨⟨⟨ht,sub_lt_iff_lt_add.mp l,t⟩,trivial⟩,
      PiNat.mem_cylinder_iff.mpr (fun j hj => (hm j hj).symm)⟩

/-- The scalar of a random tape cannot equal even one fixed rational.
A two-sided interval test also handles zero and one. -/
theorem irrational (hz : MartinLofRelative y z) : Irrational (scalar z) := by
  rintro ⟨q,hq⟩
  have hc : RC (tapeOracle y) (fun _ => scalar z) := by
    refine ⟨_,_,.const q.num.natAbs,.const q.den,fun _ => q.den_pos,fun _ => ?_⟩
    have h := congrArg abs hq
    rw [abs_of_nonneg (binary.range z).1,Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)] at h
    simpa only [Nat.cast_natAbs,Int.cast_abs] using h.symm
  let d (n : ℕ) := (1:ℝ) / 2^(n+2)
  let U (n : ℕ) := Ioo (scalar z - d n) (scalar z + d n)
  have rd : RC (tapeOracle y) (fun p : ℕ => d p.unpair.1) :=
    RC.one.div (RC.pow2 (.sum .left (.const 2)))
  have eu : Intervals y U := by
    refine ⟨fun _ => True,_,_,_,semi_check ((Check.eq .zero .zero).congr
      (by simp)),hc,rd,hc.add rd,fun n t => ?_⟩
    simp [U]
  have cost (n : ℕ) : fairHaar (scalar ⁻¹' U n) ≤ fairTestBudget n := by
    refine (binary.source_le (s:=U n) measurableSet_Ioo).trans_eq ?_
    rw [show U n = _ from rfl,Real.volume_Ioo,
      show scalar z + d n - (scalar z - d n) = 1 / (2:ℝ)^(n+1) by
        unfold d; rw [show n+2=n+1+1 by omega,pow_succ _ (n+1)]; ring]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow
      (by norm_num),ENNReal.ofReal_ofNat,ENNReal.inv_pow]
    rfl
  obtain ⟨n,hn⟩ := eu.pull.miss hz cost
  have dp : 0 < d n := by unfold d; positivity
  exact hn ⟨sub_lt_self _ dp,lt_add_of_pos_right _ dp⟩

/-- A uniformly computable sequence of nonnegative rational values. -/
def LeftCE (y z : Tape) :=
  ∃ a : ℕ → ℝ, RC (tapeOracle y) a ∧ Monotone a ∧ Tendsto a atTop (𝓝 (scalar z))

theorem normalize (hl : LeftCE y z) (hz : MartinLofRelative y z) :
    ∃ a, RC (tapeOracle y) a ∧ Approx a (scalar z) := by
  obtain ⟨b,hb,hm,ht⟩ := hl
  let a (n : ℕ) := if n = 0 then (0:ℝ) else b (n-1)
  have hr : RC (tapeOracle y) a := by
    apply (RC.branch (Check.eq .id .zero) RC.zero (hb.reindex (.diff .id (.const 1)))).congr
    intro i
    by_cases h : i = 0 <;> simp [h,a]
  have lim : Tendsto a atTop (𝓝 (scalar z)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [a] using ht
  have mi : Monotone a := by
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero =>
      obtain ⟨u,d,_,_,_,e⟩ := hb
      simp [a,e]
      positivity
    | succ n => simpa [a] using hm n.le_succ
  exact ⟨a,hr,by simp [a],mi,fun n =>
    (mi.ge_of_tendsto lim n).lt_of_ne (hr.irr (irrational hz) n),lim,(binary.range z).2⟩

end
end FirstJump.Transfer
