import IUYuMassQueries

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open Encodable
local notation "R" => ActualTotalRecursiveIn
variable {x : Tape}

/-- Row e uses the e+1 layer and contributes at most 2^(-e-2).
    The cap applies even to malformed numerical syntax or an illegal test. -/
def fits (x : Tape) (e n : ℕ) := (stage x e (e+1) n).card * 2^(e+2) ≤ 2^n

theorem fits_check {e n : ℕ → ℕ} (he : R (tapeOracle x) e) (hn : R (tapeOracle x) n) :
    Check (tapeOracle x) (fun i => fits x (e i) (n i)) :=
  .le (product (stage_r he (he.sum (.const 1)) hn).2 (twoPow (he.sum (.const 2)))) (twoPow hn)

theorem fits_iff (x : Tape) (e n : ℕ) :
    fits x e n ↔ fairHaar (stage x e (e+1) n).carrier ≤ fairTestBudget (e+1) := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by unfold fairTestBudget; finiteness)]
  change _ ↔ fairHaar.real _ ≤ _
  unfold stage fairTestBudget fits
  rw [tile_mass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

def allowed (x : Tape) (e n : ℕ) : Set Tape :=
  {y | fits x e n ∧ seen x e (e+1) n y}

theorem allowed_mass (x : Tape) (e : ℕ) :
    fairHaar (⋃ n, allowed x e n) ≤ fairTestBudget (e+1) := by
  have dir : Directed (· ⊆ ·) (allowed x e) := by
    intro m n
    by_cases h : fits x e m
    · by_cases j : fits x e n
      · rcases le_total m n with le|le
        · exact ⟨n,fun _ hy => ⟨j,seen_mono le hy.2⟩,Subset.rfl⟩
        exact ⟨m,Subset.rfl,fun _ hy => ⟨h,seen_mono le hy.2⟩⟩
      exact ⟨m,Subset.rfl,fun _ hy => (j hy.1).elim⟩
    exact ⟨n,fun _ hy => (h hy.1).elim,Subset.rfl⟩
  rw [dir.measure_iUnion]
  apply iSup_le
  intro n
  by_cases h : fits x e n
  · exact (measure_mono (fun _ hy => stage_mem.mpr hy.2)).trans ((fits_iff _ _ _).mp h)
  simp [allowed,h]

theorem all_allowed_mass (x : Tape) :
    fairHaar (⋃ e, ⋃ n, allowed x e n) ≤ fairTestBudget 0 := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (allowed_mass x)).trans ?_)
  unfold fairTestBudget
  simp_rw [show ∀ e : ℕ, e+1+1 = e+2 from fun _ => rfl,pow_add]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,pow_two,← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simp

/-- Invalid word number. It cannot match either binary head. -/
def unused : ℕ := Nat.pair 2 0 + 1
theorem unused_ne (w : Word) : encode w ≠ unused := by
  cases w with
  | nil => decide
  | cons d w =>
    simp only [encode_list_cons, unused, ne_eq, Nat.add_one, Nat.succ_inj,Nat.pair_eq_pair]
    intro h
    have hne : encode d ≠ 2 := by cases d <;> decide
    exact hne h.1

def accept (x : Tape) (k : ℕ) :=
  let e := k.unpair.2.unpair.1
  let n := k.unpair.2.unpair.2.unpair.1
  let a := k.unpair.2.unpair.2.unpair.2
  k.unpair.1 = 0 ∧ fits x e n ∧ seen x e (e+1) n a.testBit

def capped (x : Tape) (k : ℕ) :=
  if accept x k then
    encode (tapePrefix k.unpair.2.unpair.2.unpair.2.testBit k.unpair.2.unpair.2.unpair.1)
  else unused

theorem capped_recursive (x : Tape) : R (tapeOracle x) (capped x) := by
  have h : Check (tapeOracle x) (accept x) :=
    .and (.eq .left .zero) (.and (fits_check (projL .right) (projL (projR .right)))
      (seen_r (projL .right) (.sum (projL .right) (.const 1)) (projL (projR .right))
        (projR (projR .right))))
  exact h.branch (prefix_r (projR (projR .right)) (projL (projR .right))) (.const unused)

def initial (x : Tape) : ℕ →. ℕ := fun k => Part.some (capped x k)

theorem initial_sound (x : Tape) (l : ℕ) (y : Tape)
    (hy : y ∈ oracleEnumeratedLevel (initial x) l) :
    l = 0 ∧ y ∈ ⋃ e, ⋃ n, allowed x e n := by
  obtain ⟨i,w,hw,h⟩ := hy
  change encode w ∈ Part.some (capped x (Nat.pair l i)) at hw
  rw [Part.mem_some_iff,capped] at hw
  split at hw
  · rename_i ha
    simp only [accept,Nat.unpair_pair] at ha
    simp only [Nat.unpair_pair,encode_injective.eq_iff] at hw
    subst w
    exact ⟨ha.1,mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,ha.2.1,
      stage_mem.mp (ClopenCode.carrier_mem.mpr
        ⟨_,(show _ ∈ stage x i.unpair.1 (i.unpair.1+1) i.unpair.2.unpair.1 from by
          obtain ⟨a,ha',eq⟩ := bit_cover i.unpair.2.unpair.2.testBit i.unpair.2.unpair.1
          exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha',
            seen_reads le_rfl _ _ (fun j hj => (eq j hj).symm) ha.2.2⟩,prefix_eq eq⟩),h⟩)⟩⟩⟩
  exact (unused_ne w hw).elim

theorem initial_complete (x : Tape) (e n : ℕ) (hf : fits x e n) :
    (stage x e (e+1) n).carrier ⊆ oracleEnumeratedLevel (initial x) 0 := by
  intro y hy
  obtain ⟨a,_,he⟩ := bit_cover y n
  have ha := seen_reads le_rfl y a.testBit (fun i hi => (he i hi).symm) (stage_mem.mp hy)
  refine ⟨Nat.pair e (Nat.pair n a),tapePrefix y n,?_,by simp [rawCylinder]⟩
  simp only [initial,Part.mem_some_iff,capped,accept,Nat.unpair_pair,hf,ha,true_and,ite_true]
  rw [prefix_eq he]

theorem initial_test (x : Tape) : IsUniversalTest x (initial x) := by
  refine ⟨capped_recursive x,fun l => ?_,?_⟩
  · by_cases h : l = 0
    · subst l
      exact (measure_mono fun y hy => (initial_sound x 0 y hy).2).trans (all_allowed_mass x)
    have he : oracleEnumeratedLevel (initial x) l = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => h (initial_sound x l y hy).1
    simp [he]
  · intro g hg hm y hy
    obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hg
    have h := mem_iInter.mp hy (tag c+1)
    rw [← stages_exact] at h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    apply initial_complete x _ n _ hn
    rw [fits_iff]
    have u := hm (tag c+1)
    rw [← stages_exact] at u
    exact (measure_mono (subset_iUnion _ n)).trans u

theorem real_first_layer : FirstLayerInput :=
  fun x => ⟨initial x, initial_test x, oracle_stage_names x _ (capped_recursive x) 0⟩

/-- Ordinary Borel direction on the original evaluator and clopen game. -/
theorem B_implies_Y : B → Y := B_implies_Y_of_numerics real_first_layer real_jump_mass

theorem B_iff_Y : B ↔ Y := ⟨B_implies_Y,Y_implies_B⟩

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
