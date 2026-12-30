import FirstJump.Minima.Compact

/-! Consequences for closed witnesses and closed singleton recovery. -/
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

theorem UniformOpen.closed_compl {U : ℕ → Set Tape} (h : UniformOpen y U) (n : ℕ) :
    EffectivelyClosed y (U n)ᶜ := by
  obtain ⟨f,r,e⟩ := h
  let g : ℕ →. ℕ := fun i => f (Nat.pair n i.unpair.2)
  have q : Nat.RecursiveIn (tapeOracle y) g := by
    have u := r.comp (ActualTotalRecursiveIn.pair (.const n) .right)
    have eq : g = fun i : ℕ => (Part.some (Nat.pair n i.unpair.2)).bind f :=
      funext fun i => (Part.bind_some _ _).symm
    rw [eq]
    exact u
  refine ⟨g,q,?_⟩
  rw [compl_compl,e]
  ext w
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,g,Nat.unpair_pair]

theorem EffectivelyClosed.singleton (h : EffectivelyClosed y {m}) : ActualTuringLe m y := by
  have b : R (tapeOracle y) (fun i => i.unpair.1+1) := .sum .left (.const 1)
  have u := h.semi_disjoint
    (P:=fun i w => i.unpair.2 ≠ tapeNat w i.unpair.1) b
    (fun i _ _ d t a => t (a.trans (congrArg Bool.toNat (d _ (Nat.lt_succ_self _))).symm))
    (Check.eq (projR .left) (digit_r .right (projL .left))).not
  apply ce_graph
  apply (u.sub .right).congr
  intro p
  simp [graph]

private def survivors (y : Tape) (e s : ℕ) := tiles s (fun w => ¬ seen y e 0 s w)

private theorem survivors_eq (y : Tape) (e s : ℕ) :
    (survivors y e s).carrier = (stage y e 0 s).carrierᶜ := by
  ext w
  rw [mem_compl_iff,stage_mem]
  exact tiles_mem (A:=fun w => ¬ seen y e 0 s w) (n:=s) (fun a b u v f => v (seen_reads le_rfl b a (fun i hi => (u i hi).symm) f)) w

private def small (y : Tape) (e n s : ℕ) :=
  (survivors y e s).card * 2^(n+1) ≤ 2^s

private theorem small_iff (y : Tape) (e n s : ℕ) :
    small y e n s ↔ fairHaar (stage y e 0 s).carrierᶜ ≤ fairTestBudget n := by
  rw [← survivors_eq,← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold fairTestBudget; finiteness)]
  change _ ↔ fairHaar.real _ ≤ _
  unfold small survivors fairTestBudget
  rw [tile_mass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

private theorem small_r (y : Tape) (e : ℕ) :
    Check (tapeOracle y) (fun i => small y e i.unpair.1 i.unpair.2) := by
  have d : R (tapeOracle y) (fun s => (survivors y e s).card) :=
    (tiles_r (fun s w => ¬ seen y e 0 s w) .id
      (seen_r (.const e) (.const 0) .left .right).not).2
  exact Check.le (product (d.comp .right) (twoPow (.sum .left (.const 1)))) (twoPow .right)

private theorem cover_uniform {e : ℕ} {s : ℕ → ℕ} (r : R (tapeOracle y) s) :
    UniformOpen y (fun i => (stage y e 0 (s i)).carrierᶜ) := by
  obtain ⟨f,h,t⟩ := RR.Prediction.guard
    (semi_check (seen_r (x:=y) (.const e) (.const 0) (r.comp .left) .right).not)
    (prefix_r .right (r.comp .left))
  refine ⟨f,h,fun n => ?_⟩
  ext w
  simp only [mem_compl_iff,stage_mem,oracleEnumeratedLevel,mem_ofPred_eq,
    t,Function.comp_apply,Nat.unpair_pair,encode_injective.eq_iff]
  constructor
  · intro a
    obtain ⟨d,_,u⟩ := bit_cover w (s n)
    refine ⟨d,_,⟨fun q => a (seen_reads le_rfl _ _ u q),rfl⟩,?_⟩
    rw [rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr fun j hj => (u j hj).symm
  rintro ⟨d,_,⟨a,rfl⟩,p⟩ q
  rw [rawCylinder_at] at p
  exact a (seen_reads le_rfl _ _ (PiNat.mem_cylinder_iff.mp p) q)

/-- A relative random cannot lie in a null effectively closed class. -/
theorem EffectivelyClosed.positive (c : EffectivelyClosed y K) (u : m ∈ K)
    (r : MartinLofRelative y m) : 0 < fairHaar K := by
  by_contra! a
  obtain ⟨e,he⟩ := c.stages
  have ant : Antitone (fun s => (stage y e 0 s).carrierᶜ) :=
    fun _ _ l => compl_subset_compl.mpr (stage_mono y e 0 l)
  have lim := tendsto_measure_iInter_atTop (μ:=fairHaar)
    (fun s => (stage y e 0 s).carrier_clopen.compl.1.measurableSet.nullMeasurableSet)
    ant ⟨0,measure_ne_top _ _⟩
  rw [← compl_iUnion,← he,compl_compl,le_bot_iff.mp a] at lim
  have ex (n : ℕ) : ∃ s, small y e n s := by
    have pos : 0 < fairTestBudget n := by
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
    obtain ⟨s,hs⟩ := (lim.eventually (gt_mem_nhds pos)).exists
    exact ⟨s,(small_iff _ _ _ _).mpr (le_of_lt hs)⟩
  have recS := least_checked (F:=small y e) (small_r y e) ex
  obtain ⟨n,hn⟩ := (cover_uniform (e:=e) recS).misses
    (fun i => (small_iff _ _ _ _).mp (Nat.find_spec (ex i))) r
  apply hn
  intro h
  have b : m ∈ Kᶜ := by
    rw [he]
    exact mem_iUnion.mpr ⟨_,h⟩
  exact b u

end
end FirstJump.Minima
