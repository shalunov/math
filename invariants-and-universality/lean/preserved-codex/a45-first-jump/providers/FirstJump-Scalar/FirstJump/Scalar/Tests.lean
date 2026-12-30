import FirstJump.Scalar.Binary
import RR.Universal

open Set MeasureTheory Encodable
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (fairHaar)
open RR.Enum
open RR.Binary (num)
open scoped Classical ENNReal
namespace FirstJump.Scalar
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {x r m w : Tape}

theorem num_rec {O : Set (ℕ →. ℕ)} {k n : ℕ → ℕ} (hk : R O k) (hn : R O n) :
    R O (fun i => num (k i).testBit (n i)) :=
  loop (fun a j => num a.testBit j) (fun a j v => 2*v + tapeNat a.testBit j) .zero
    (.sum (product (.const 2) (projR .right)) (digit_r .left (projL .right)))
    (fun _ _ => rfl) hk hn



/-- An actual uniform partial recursive enumeration of raw cylinders. -/
def Enumerates (x : Tape) (U : ℕ → Set Tape) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f ∧ ∀ k, oracleEnumeratedLevel f k = U k

def ReadCode (O : Set (ℕ →. ℕ)) (P : ℕ → ℕ → Tape → Prop) : Prop :=
  (∀ k n, Reads n (P k n)) ∧
  ∀ {k n a : ℕ → ℕ}, R O k → R O n → R O a →
    Semi O (fun i => P (k i) (n i) (a i).testBit)

theorem enumerate_in {O : Set (ℕ →. ℕ)} {P : ℕ → ℕ → Tape → Prop} (hp : ReadCode O P) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧ ∀ k, oracleEnumeratedLevel f k = {y | ∃ n, P k n y} := by
  have hs := hp.2 .left (projL .right) (projR .right)
  obtain ⟨f,hf,e⟩ := RR.Prediction.guard hs (prefix_r (projR .right) (projL .right))
  refine ⟨f,hf,fun k => ?_⟩
  ext y
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,e,Nat.unpair_pair,encode_injective.eq_iff]
  constructor
  · rintro ⟨i,u,⟨h,rfl⟩,hy⟩
    rw [rawCylinder_at] at hy
    exact ⟨_,hp.1 _ _ _ y (fun j hj => (PiNat.mem_cylinder_iff.mp hy _ hj).symm) h⟩
  rintro ⟨n,h⟩
  obtain ⟨a,_,ha⟩ := bit_cover y n
  have h' := hp.1 k n y a.testBit (fun i hi => (ha i hi).symm) h
  exact ⟨Nat.pair n a,tapePrefix a.testBit n,by simp [h'],by
    rw [rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr (fun i hi => (ha i hi).symm)⟩

abbrev Witnesses (x : Tape) := ReadCode (tapeOracle x)

theorem enumerate_reads {P : ℕ → ℕ → Tape → Prop} (hp : Witnesses x P) :
    Enumerates x (fun k => {y | ∃ n, P k n y}) := enumerate_in hp

theorem oracle_witnesses (f : ℕ →. ℕ) (hf : Nat.RecursiveIn (tapeOracle x) f) :
    ∃ P, Witnesses x P ∧ ∀ k y, y ∈ oracleEnumeratedLevel f k ↔ ∃ n, P k n y := by
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hf
  refine ⟨fun k n => seen x (tag c) k n, ⟨fun _ _ => seen_reads le_rfl,
    fun hk hn ha => semi_check (seen_r (.const _) hk hn ha)⟩,fun k y => ?_⟩
  rw [← stages_exact,mem_iUnion]
  exact exists_congr fun _ => stage_mem

def universalCell (x : Tape) (k n : ℕ) (y : Tape) :=
  ∃ e, RR.Universal.allowed x e (e+k+1) n ∧ seen x e (e+k+1) n y

theorem universal_witnesses (x : Tape) : Witnesses x (universalCell x) := by
  constructor
  · rintro _ _ _ _ h ⟨e,u,t⟩
    exact ⟨e,u,seen_reads le_rfl _ _ h t⟩
  intro k n a hk hn ha
  unfold universalCell
  apply semi_ex
  have l := (ActualTotalRecursiveIn.right (O:=tapeOracle x) |>.sum (hk.comp .left)).sum (.const 1)
  apply semi_check
  exact (Check.le (product (stage_r .right l (hn.comp .left)).2 (twoPow (l.sum (.const 1))))
    (twoPow (hn.comp .left))).and (seen_r .right l (hn.comp .left) (ha.comp .left))

theorem universal_enumerates (x : Tape) : Enumerates x (RR.Universal.level x) := by
  obtain ⟨f,hf,e⟩ := enumerate_reads (universal_witnesses x)
  refine ⟨f,hf,fun k => ?_⟩
  rw [e]
  ext y
  simp only [mem_ofPred_eq,universalCell,RR.Universal.level,RR.Universal.component,mem_iUnion]
  exact exists_comm

/-- This rejects a rational scalar without choosing one of its expansions. -/
def rationalCell (a b k n : ℕ) (w : Tape) : Prop :=
  n = k+2 ∧ b*num w n ≤ a*2^n ∧ a*2^n ≤ b*(num w n+1)

theorem rational_witnesses (x : Tape) (a b : ℕ) : Witnesses x (rationalCell a b) := by
  constructor
  · intro _ _ _ _ h
    unfold rationalCell
    rw [RR.Binary.num_eq h]
    exact id
  intro k n y hk hn hy
  have q := product (ActualTotalRecursiveIn.const a) (twoPow hn)
  have u := num_rec hy hn
  exact semi_check ((Check.eq hn (hk.sum (.const 2))).and
    ((Check.le (product (.const b) u) q).and (Check.le q (product (.const b) (u.sum (.const 1))))))

theorem rational_iff {a b k n : ℕ} (hb : 0 < b) (w : Tape) :
    rationalCell a b k n w ↔ n = k+2 ∧ (a:ℝ)/b ∈ Icc (lo w n) (hi w n) := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  unfold rationalCell lo hi
  rw [mem_Icc,div_le_div_iff₀ (by positivity) h,div_le_div_iff₀ h (by positivity),
    mul_comm (num w n:ℝ) (b:ℝ),mul_comm ((num w n:ℝ)+1) (b:ℝ)]
  norm_cast

theorem rational_mass (a b k : ℕ) (hb : 0 < b) :
    fairHaar {w | ∃ n, rationalCell a b k n w} ≤ fairTestBudget k := by
  let q := (a:ℝ)/b
  let δ := ((2:ℝ)^(k+2))⁻¹
  have sub : {w | ∃ n, rationalCell a b k n w} ⊆ val ⁻¹' Icc (q-δ) (q+δ) := by
    rintro w ⟨n,h⟩
    obtain ⟨rfl,ha,hb'⟩ := (rational_iff hb w).mp h
    change val w ∈ Icc (q-δ) (q+δ)
    unfold q δ
    constructor <;> linarith [(enclosed w (k+2)).1,(enclosed w (k+2)).2,width w (k+2)]
  refine (measure_mono sub).trans ((val_preserving.measure_preimage_le _).trans
    ((Measure.restrict_le_self _).trans_eq ?_))
  rw [Real.volume_Icc,show q+δ-(q-δ) = ((2:ℝ)^(k+1))⁻¹ by
    unfold δ; rw [show k+2=k+1+1 by omega,pow_succ]; field_simp; ring,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,fairTestBudget,ENNReal.inv_pow]

theorem random_irrational (hm : MartinLofRelative x m) : Irrational (val m) := by
  rintro ⟨q,hq⟩
  have eq : val m = (q.num.natAbs:ℝ)/q.den := by
    rw [← hq]
    have h : 0 ≤ (q:ℝ) := hq.symm ▸ (val_mem m).1
    conv_lhs => rw [← abs_of_nonneg h, Rat.cast_def,abs_div]
    simp
  obtain ⟨f,hf,e⟩ := enumerate_reads (rational_witnesses x q.num.natAbs q.den)
  obtain ⟨k,h⟩ := hm f hf (fun k => by rw [e]; exact rational_mass _ _ _ q.den_pos)
  rw [e] at h
  exact h ⟨k+2,(rational_iff q.den_pos m).mpr ⟨rfl,eq ▸ enclosed m (k+2)⟩⟩

end
end FirstJump.Scalar
