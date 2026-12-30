import FirstJump.Minima.Jump
import FirstJump.Minima.LeftCE
import FirstJump.Minima.Pair

/-! The forward implications are pointwise or cofinal. They use no regularity
of F, and do not choose oracle programs uniformly in the base. -/
open Set MeasureTheory Encodable
open Filter hiding join
open scoped ENNReal Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_split split_measurePreserving)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport RR.Binary
namespace FirstJump.Minima
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {x y z m : Tape} {K : Set Tape}

theorem random_not_le (h : MartinLofRelative y x) : ¬ ActualTuringLe x y := by
  intro d
  let P (k a : ℕ) := ∀ i < k+2, tapeNat a.testBit i = tapeNat x i
  have u : Semi (tapeOracle y) (fun p => P p.unpair.1 p.unpair.2) := by
    have r : R (tapeOracle y) (tapeNat x) := d
    apply semi_check
    unfold P
    apply Check.all (.sum .left (.const 2))
    exact Check.eq (digit_r (projR .left) .right) (r.comp .right)
  have v (k a b : ℕ) (p : P k a) (q : P k b) :
      RR.Prediction.word k a = RR.Prediction.word k b :=
    prefix_eq fun i hi => RR.Prediction.same_bit ((p i hi).trans (q i hi).symm)
  obtain ⟨k,hk⟩ := RR.Prediction.prediction (P:=P) u v h
  obtain ⟨a,_,ha⟩ := bit_cover x (k+2)
  apply hk k le_rfl
  refine ⟨a,fun i hi => congrArg Bool.toNat (ha i hi),?_⟩
  rw [RR.Prediction.word,rawCylinder_at]
  exact PiNat.mem_cylinder_iff.mpr fun i hi => (ha i hi).symm

def CommonRandom (y v : Tape) :=
  ∃ r, MartinLofRelative y r ∧ ActualTuringLe r (jumpTape y) ∧ ActualTuringLe r v

def NonBase (y v : Tape) :=
  ∃ d, ActualTuringLe d (jumpTape y) ∧ ActualTuringLe d v ∧
    ¬ ∃ z, MartinLofRelative (join (y,d)) z ∧ ActualTuringLe d (join (y,z))

def TwoTests (y v m : Tape) :=
  ∃ V W : ℕ → Set Tape, UniformOpen v V ∧ UniformOpen (jumpTape y) W ∧
    ∀ n, m ∈ V n ∧ fairHaar (V n \ W n) = 0 ∧ fairHaar (W n) ≤ fairTestBudget n

def CommonTest (y v : Tape) :=
  ∃ m, MartinLofRelative y m ∧ LeftCE y m ∧ TwoTests y v m

theorem commonRandom_of_jump (d : ActualTuringLe (jumpTape y) x) : CommonRandom y x := by
  obtain ⟨m,h⟩ := exists_randomMinimum y
  exact ⟨m,h.1,h.le_jump,h.le_jump.trans d⟩

theorem CommonRandom.nonBase (h : CommonRandom y x) : NonBase y x := by
  obtain ⟨r,u,b,t⟩ := h
  refine ⟨r,b,t,?_⟩
  rintro ⟨z,s,d⟩
  exact random_not_le (swap_random u s) d

/-- The same oracle enumeration works in both oracles at every minimum. -/
theorem NonBase.same_enumeration (d : ActualTuringLe y x) (h : NonBase y x)
    (r : RandomMinimum y m) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f ∧
      Nat.RecursiveIn (tapeOracle (jumpTape y)) f ∧
      ∀ n, m ∈ oracleEnumeratedLevel f n ∧ fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
  obtain ⟨w,b,t,g⟩ := h
  have q : ¬ MartinLofRelative (join (y,w)) m := fun u => g ⟨m,u,b.trans r.jump_le⟩
  obtain ⟨f,a,e⟩ := universal_uniform (join (y,w))
  refine ⟨f,recursive_oracle_mono (join_upper d t) a,
    recursive_oracle_mono (join_upper (le_jumpTape _) b) a,fun n => ?_⟩
  rw [← e]
  exact ⟨Classical.byContradiction fun v => q (RR.Universal.avoid v),RR.Universal.level_mass _ _⟩

theorem NonBase.twoTests (d : ActualTuringLe y x) (h : NonBase y x)
    (r : RandomMinimum y m) : TwoTests y x m := by
  obtain ⟨f,a,b,e⟩ := h.same_enumeration d r
  exact ⟨oracleEnumeratedLevel f,oracleEnumeratedLevel f,⟨f,a,fun _ => rfl⟩,⟨f,b,fun _ => rfl⟩,
    fun i => ⟨(e i).1,by simp,(e i).2⟩⟩

theorem NonBase.commonTest (d : ActualTuringLe y x) (h : NonBase y x) : CommonTest y x := by
  obtain ⟨m,r⟩ := exists_randomMinimum y
  exact ⟨m,r.1,r.leftCE,h.twoTests d r⟩

def Cofinal (P : Tape → Prop) := ∀ b, ∃ y, ActualTuringLe b y ∧ P y

variable {F : Tape → Tape}

theorem i_to_ii (h : RR.Cone (fun y => ActualTuringLe (jumpTape y) (F y))) :
    Cofinal (fun y => CommonRandom y (F y)) := by
  obtain ⟨b,hb⟩ := h
  intro a
  obtain ⟨y,ha,hy⟩ := tape_cones_meet a b
  exact ⟨y,ha,commonRandom_of_jump (hb y hy)⟩

theorem ii_to_iii (h : Cofinal (fun y => CommonRandom y (F y))) :
    Cofinal (fun y => NonBase y (F y)) := by
  intro b
  obtain ⟨y,hy,p⟩ := h b
  exact ⟨y,hy,p.nonBase⟩

theorem iii_to_iv (d : RR.Cone (fun y => ActualTuringLe y (F y)))
    (h : Cofinal (fun y => NonBase y (F y))) :
    Cofinal (fun y => CommonTest y (F y)) := by
  obtain ⟨b,hb⟩ := d
  intro a
  obtain ⟨t,ha,ht⟩ := tape_cones_meet a b
  obtain ⟨y,hy,p⟩ := h t
  exact ⟨y,ActualTuringLe.trans ha hy,p.commonTest (hb y (ActualTuringLe.trans ht hy))⟩


/-- Actual quotient degrees. Here RR.At permits any representative of the
output degree. No selection of representatives as a function is needed. -/
theorem degree_i_to_ii {H : ActualDegrees → ActualDegrees}
    (h : RR.Cone (RR.At H (fun y v => ActualTuringLe (jumpTape y) v))) :
    Cofinal (RR.At H CommonRandom) := by
  obtain ⟨b,hb⟩ := h
  intro a
  obtain ⟨y,ha,hy⟩ := tape_cones_meet a b
  obtain ⟨v,hv,d⟩ := hb y hy
  exact ⟨y,ha,v,hv,commonRandom_of_jump d⟩

theorem degree_ii_to_iii {H : ActualDegrees → ActualDegrees}
    (h : Cofinal (RR.At H CommonRandom)) : Cofinal (RR.At H NonBase) := by
  intro b
  obtain ⟨y,hy,v,hv,p⟩ := h b
  exact ⟨y,hy,v,hv,p.nonBase⟩

theorem degree_iii_to_iv {H : ActualDegrees → ActualDegrees}
    (d : RR.Cone (RR.At H ActualTuringLe))
    (h : Cofinal (RR.At H NonBase)) : Cofinal (RR.At H CommonTest) := by
  obtain ⟨b,hb⟩ := d
  intro a
  obtain ⟨t,ha,ht⟩ := tape_cones_meet a b
  obtain ⟨y,hy,v,hv,p⟩ := h t
  obtain ⟨u,hu,c⟩ := hb y (ActualTuringLe.trans ht hy)
  have d : ActualTuringLe y v := c.trans ((actualDegree_eq_iff u v).mp (hu.symm.trans hv)).1
  exact ⟨y,ActualTuringLe.trans ha hy,v,hv,p.commonTest d⟩

end
end FirstJump.Minima
