import RR.Separation
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport
namespace RR.Universal
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x y : Tape} {a b e l n : ℕ → ℕ}

def allowed (x : Tape) (e l n : ℕ) :=
  (stage x e l n).card * 2^(l+1) ≤ 2^n

theorem allowed_iff (x : Tape) (e l n : ℕ) :
    allowed x e l n ↔ fairHaar (stage x e l n).carrier ≤ fairTestBudget l := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by unfold fairTestBudget; finiteness)]
  change _ ↔ fairHaar.real _ ≤ _
  unfold stage fairTestBudget allowed
  rw [tile_mass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

def component (x : Tape) (e l n : ℕ) : Set Tape :=
  {y | allowed x e l n ∧ seen x e l n y}

def level (x : Tape) (m : ℕ) := ⋃ e, ⋃ n, component x e (e+m+1) n

theorem component_mass (x : Tape) (e l : ℕ) :
    fairHaar (⋃ n, component x e l n) ≤ fairTestBudget l := by
  have dir : Directed (· ⊆ ·) (component x e l) := by
    intro m n
    by_cases h : allowed x e l m
    · by_cases j : allowed x e l n
      · rcases le_total m n with le|le
        · exact ⟨n,fun _ hy => ⟨j,seen_mono le hy.2⟩,Subset.rfl⟩
        exact ⟨m,Subset.rfl,fun _ hy => ⟨h,seen_mono le hy.2⟩⟩
      exact ⟨m,Subset.rfl,fun _ hy => (j hy.1).elim⟩
    exact ⟨n,fun _ hy => (h hy.1).elim,Subset.rfl⟩
  rw [dir.measure_iUnion]
  apply iSup_le
  intro n
  by_cases h : allowed x e l n
  · exact (measure_mono fun _ hy => stage_mem.mpr hy.2).trans ((allowed_iff _ _ _ _).mp h)
  simp [component,h]

theorem level_mass (x : Tape) (m : ℕ) : fairHaar (level x m) ≤ fairTestBudget m := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun e =>
    component_mass x e (e+m+1)).trans (le_of_eq ?_))
  unfold fairTestBudget
  simp_rw [Nat.add_assoc,pow_add _ _ (m+(1+1))]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    show m+(1+1)=m+1+1 by omega,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem avoid {m : ℕ} (u : y ∉ level x m) : MartinLofRelative x y := by
  intro g hg hm
  by_contra! h
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hg
  have p := h (tag c+m+1)
  rw [← stages_exact] at p
  obtain ⟨n,v⟩ := mem_iUnion.mp p
  apply u
  refine mem_iUnion.mpr ⟨tag c,mem_iUnion.mpr ⟨n,?_,stage_mem.mp v⟩⟩
  rw [allowed_iff]
  have w := hm (tag c+m+1)
  rw [← stages_exact] at w
  exact (measure_mono (subset_iUnion _ n)).trans w

/-- Both names vary. The stage bounds all the bits consulted on either tape. -/
theorem seen_mask (ha : R O a) (he : R O e) (hl : R O l) (hn : R O n) (hb : R O b) :
    Check O (fun k => seen (a k).testBit (e k) (l k) (n k) (b k).testBit) := by
  unfold seen
  apply Check.ex hn
  apply Check.ex (hn.comp .left)
  apply Check.and (valid_mask (ha.comp (projL .left)) .right)
  apply Check.ex (hn.comp (projL .left))
  exact check_row (projR .left) (he.comp (projL (projL .left)))
    (.pair (hl.comp (projL (projL .left))) (projR (projL .left)))
    (prefix_r (hb.comp (projL (projL .left))) .right)

theorem allowed_mask (ha : R O a) (he : R O e) (hl : R O l) (hn : R O n) :
    Check O (fun k => allowed (a k).testBit (e k) (l k) (n k)) := by
  have d := (tiles_r (fun k => seen (a k).testBit (e k) (l k) (n k)) hn
    (seen_mask (ha.comp .left) (he.comp .left) (hl.comp .left) (hn.comp .left) .right)).2
  exact Check.le (product d (twoPow (hl.sum (.const 1)))) (twoPow hn)

theorem stage_eq {e l n : ℕ} (u : ∀ i < n, x i = y i) :
    stage x e l n = stage y e l n := by
  have sub {r s : Tape} (w : ∀ i < n, r i = s i) (z : Tape) :
      seen r e l n z → seen s e l n z := by
    rintro ⟨i,g,t,l',v,h⟩
    exact ⟨i,g,t,l',valid_transfer v
      (fun j hj => congrArg Bool.toNat (w j (hj.trans l'))),h⟩
  have f : seen x e l n = seen y e l n :=
    funext fun z => propext ⟨sub u z,sub (fun i hi => (u i hi).symm) z⟩
  rw [stage,stage,f]

def prefixOK (X : Record) (c a n : ℕ) :=
  ∀ i < n, Nat.pair c (Nat.pair i (tapeNat a.testBit i)) ∈ X

def raw (X : Record) (m : ℕ) :=
  ∃ e n a b : ℕ, prefixOK X 0 a n ∧ prefixOK X 1 b n ∧
    allowed a.testBit e (e+m+1) n ∧ seen a.testBit e (e+m+1) n b.testBit

theorem raw_test : Test raw := by
  unfold raw
  apply test_ex
  apply test_ex
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold prefixOK
    apply test_all (fun _ => projR (projL .left))
    exact test_mem fun _ =>
      .pair (.const 0) (.pair .right (digit_r (projR (projL .left)) .right))
  apply Test.and
  · unfold prefixOK
    apply test_all (fun _ => projR (projL .left))
    exact test_mem fun _ =>
      .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  apply test_check
  intro O
  have m' : R O (fun p => p.unpair.1.unpair.1.unpair.1.unpair.1) := projL (projL (projL .left))
  have e' : R O (fun p => p.unpair.1.unpair.1.unpair.1.unpair.2) := projR (projL (projL .left))
  have l' := (e'.sum m').sum (.const 1)
  exact (allowed_mask (projR .left) e' l' (projR (projL .left))).and
    (seen_mask (projR .left) e' l' (projR (projL .left)) .right)

theorem raw_exact (x y : Tape) (m : ℕ) :
    raw (columns (graph x) (graph y)) m ↔ y ∈ level x m := by
  simp only [raw,level,mem_iUnion]
  apply exists_congr
  intro e
  apply exists_congr
  intro n
  have eq (a b : ℕ) (p : ∀ i < n, a.testBit i = x i) (q : ∀ i < n, b.testBit i = y i) :
      allowed a.testBit e (e+m+1) n ∧ seen a.testBit e (e+m+1) n b.testBit ↔
      y ∈ component x e (e+m+1) n := by
    rw [← stage_mem,stage_eq p]
    unfold allowed
    rw [stage_eq p,stage_mem]
    exact and_congr_right fun _ => ⟨seen_reads le_rfl _ _ q,
      seen_reads le_rfl _ _ (fun i hi => (q i hi).symm)⟩
  constructor
  · rintro ⟨a,b,v,w,t⟩
    exact (eq a b
      (fun i hi => Prediction.same_bit ((graph_pair _ _ _).mp ((col_zero _ _ _).mp (v i hi))))
      (fun i hi => Prediction.same_bit ((graph_pair _ _ _).mp ((col_one _ _ _).mp (w i hi))))).mp t
  intro h
  obtain ⟨a,_,p⟩ := bit_cover x n
  obtain ⟨b,_,q⟩ := bit_cover y n
  exact ⟨a,b,fun i hi => (col_zero _ _ _).mpr ((graph_pair _ _ _).mpr (congrArg _ (p i hi))),
    fun i hi => (col_one _ _ _).mpr ((graph_pair _ _ _).mpr (congrArg _ (q i hi))),
    (eq a b p q).mpr h⟩

end
end RR.Universal
