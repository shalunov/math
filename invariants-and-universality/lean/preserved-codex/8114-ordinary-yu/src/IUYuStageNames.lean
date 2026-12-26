import IUYuStageTiles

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

open InvariantsUniversality.Chapter8.RawBudgetGame (rawCylinder_eq rawCylinder_closed)
open Encodable

theorem word_mass (w : Word) : fairHaar.real (rawCylinder w) = ((2 : ℝ)^w.length)⁻¹ := by
  have h : rawCylinder w = {x : Tape | ∀ i : Fin w.length, x i = w[i.val]} := by
    rw [rawCylinder_eq]
    ext x
    simp
  rw [measureReal_def,h,originalFairPrefix844]
  simp

theorem tile_mass (n : ℕ) (A : Tape → Prop) :
    fairHaar.real (tiles n A).carrier = ((tiles n A).card : ℝ) / 2^n := by
  have hd : (↑(tiles n A) : Set Word).PairwiseDisjoint rawCylinder := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    intro y hy hz
    change tapePrefix y u.length = u at hy
    change tapePrefix y v.length = v at hz
    rw [tile_length hu] at hy
    rw [tile_length hv] at hz
    exact hne (hy.symm.trans hz)
  rw [ClopenCode.carrier, measureReal_biUnion_finset hd (fun w _ => (rawCylinder_closed w).measurableSet)]
  calc
    _ = ∑ _w ∈ tiles n A, ((2 : ℝ)^n)⁻¹ := Finset.sum_congr rfl fun w hw => by
        rw [word_mass,tile_length hw]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

def stageDigit (x : Tape) (e l n : ℕ) := (stage x e l n).card * 2^(n+5)

theorem stageDigit_r (x : Tape) (e l : ℕ) :
    ActualTotalRecursiveIn (tapeOracle x) (stageDigit x e l) :=
  product (stage_r (.const e) (.const l) .id).2 (twoPow (.sum .id (.const 5)))

theorem stageDigit_exact (x : Tape) (e l n : ℕ) :
    (stageDigit x e l n : ℝ) / splitScale n = fairHaar.real (stage x e l n).carrier := by
  have he : splitScale n = (2:ℝ)^n * 2^(n+5) := by
    rw [splitScale,pow_succ,pow_add,show (4:ℝ) = 2*2 by norm_num,mul_pow]
    ring
  unfold stageDigit stage
  rw [tile_mass,he]
  push_cast
  field_simp

/-- A single property of an index is needed for finite names. It is proved
    below for every program on the original oracle, including partial ones. -/
theorem stage_names_of_index (x : Tape) (e l : ℕ) (V : Set Tape)
    (h : (⋃ n, (stage x e l n).carrier) = V) : StageNames x V := by
  refine ⟨stage x e l,gap x e l,stageDigit x e l,h,stage_mono x e l,
    fun _ _ hle => gap_exact x e l hle,(stage_r (.const e) (.const l) .id).1,gap_r x e l,
    stageDigit_r x e l,fun n => ?_⟩
  rw [stageDigit_exact]
  exact ⟨le_rfl,le_add_of_nonneg_right (by unfold splitScale; positivity)⟩

theorem oracle_stage_names (x : Tape) (p : ℕ →. ℕ) (hp : Nat.RecursiveIn (tapeOracle x) p)
    (l : ℕ) : StageNames x (oracleEnumeratedLevel p l) := by
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hp
  exact stage_names_of_index x (tag c) l _ (stages_exact x c l)

theorem oracle_effective_of_upper (x : Tape) (p : ℕ →. ℕ)
    (hp : Nat.RecursiveIn (tapeOracle x) p) (l : ℕ)
    (h : UpperName x (oracleEnumeratedLevel p l)) :
    EffectiveOpen x (oracleEnumeratedLevel p l) :=
  combine_names (ActualTuringLe.refl _) (ActualTuringLe.refl _) (oracle_stage_names x p hp l) h

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
