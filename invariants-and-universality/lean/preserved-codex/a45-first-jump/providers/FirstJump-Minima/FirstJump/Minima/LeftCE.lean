import FirstJump.Minima.Compact

/-! The successive least clopen paths give increasing computable dyadics. -/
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

/-- A computable sequence of rationals, here with denominators 2^s.
Dyadic numerators may repeat the same rational value at the next stage. -/
def LeftCE (y m : Tape) : Prop :=
  ∃ a : ℕ → ℕ, R (tapeOracle y) a ∧ a 0 = 0 ∧
    Monotone (fun s => (a s : ℝ) / 2^s) ∧
    Tendsto (fun s => (a s : ℝ) / 2^s) atTop (𝓝 (number m).val)

/-- Explicit rational names for clients using numerator and denominator functions. -/
theorem LeftCE.rationals (h : LeftCE y m) :
    ∃ a b : ℕ → ℕ, R (tapeOracle y) a ∧ R (tapeOracle y) b ∧
      a 0 = 0 ∧ (∀ s, 0 < b s) ∧ Monotone (fun s => (a s : ℚ) / b s) ∧
      Tendsto (fun s => (((a s : ℚ) / b s : ℚ) : ℝ)) atTop (𝓝 (number m).val) := by
  obtain ⟨a,r,e,h,t⟩ := h
  refine ⟨a,fun s => 2^s,r,twoPow .id,e,fun _ => by positivity,?_,?_⟩
  · intro i j hij
    have g := h hij
    change (a i : ℝ) / 2^i ≤ (a j : ℝ) / 2^j at g
    change (a i : ℚ) / ((2^i : ℕ) : ℚ) ≤ (a j : ℚ) / ((2^j : ℕ) : ℚ)
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    exact g
  push_cast
  exact t

def trunc (x : Tape) (s : ℕ) : ℝ := (num x s : ℝ) / 2^s

theorem trunc_tendsto (x : Tape) : Tendsto (trunc x) atTop (𝓝 (number x).val) := by
  have t := (Real.summable_ofDigitsTerm (digits:=digits x)).hasSum.tendsto_sum_nat
  simp only [sum_digits] at t
  exact t

theorem trunc_mono (x : Tape) : Monotone (trunc x) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold trunc
  rw [← sum_digits,← sum_digits,Finset.sum_range_succ]
  exact le_add_of_nonneg_right Real.ofDigitsTerm_nonneg

theorem trunc_le {i : ℕ} (h : num x i ≤ num y i) : trunc x i ≤ trunc y i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem trunc_scalar (x : Tape) (i : ℕ) : trunc x i ≤ (number x).val :=
  (div_le_iff₀ (by positivity : (0:ℝ) < 2^i)).mpr (bounds x i).1

theorem stage_minima {e : ℕ} (he : Kᶜ = ⋃ s, (stage y e 0 s).carrier)
    (u : m ∈ K) (l : ∀ z ∈ K, LexLE m z) :
    ∃ w : ℕ → Tape, (∀ s, w s ∉ (stage y e 0 s).carrier) ∧
      (∀ s z, z ∉ (stage y e 0 s).carrier → LexLE (w s) z) ∧
      (∀ s t, s ≤ t → LexLE (w s) (w t)) ∧ (∀ s, LexLE (w s) m) ∧
      (∀ i, ∀ᶠ s in atTop, num (w s) i = num m i) := by
  let B (s : ℕ) := (stage y e 0 s).carrier
  have inc := stage_mono y e 0
  have a (s : ℕ) : m ∉ B s := by
    intro h
    have q : m ∈ Kᶜ := he.symm ▸ (show m ∈ ⋃ t, (stage y e 0 t).carrier from mem_iUnion.mpr ⟨s,h⟩)
    exact q u
  have ex (s : ℕ) := least_of_closed (K:=(B s)ᶜ)
    (stage y e 0 s).carrier_clopen.2.isClosed_compl ⟨m,a s⟩
  choose w hw g using ex
  have low (s : ℕ) := g s m (a s)
  refine ⟨w,hw,g,fun s t h => g s (w t) (fun d => hw t (inc h d)),low,fun i => ?_⟩
  have c : IsCompact {x | num x i < num m i} :=
    (finite_clopen (n:=i) (P:=fun x => num x i < num m i)
      (fun _ _ p t => lt_of_eq_of_lt (num_eq p).symm t)).1.isCompact
  have sub : {x | num x i < num m i} ⊆ ⋃ s, B s := by
    change _ ⊆ ⋃ s, (stage y e 0 s).carrier
    rw [← he]
    exact fun z v hz => (lex_iff.mp (l z hz) i).not_gt v
  obtain ⟨s,hs⟩ := c.elim_directed_cover B
    (fun j => (stage y e 0 j).carrier_clopen.2) sub inc.directed_le
  filter_upwards [eventually_ge_atTop s] with t ht
  exact le_antisymm (lex_iff.mp (low t) i)
    (le_of_not_gt fun h => hw t (inc ht (hs h)))

theorem stage_digits_recursive {e : ℕ} {w : ℕ → Tape}
    (a : ∀ s, w s ∉ (stage y e 0 s).carrier)
    (b : ∀ s z, z ∉ (stage y e 0 s).carrier → LexLE (w s) z) :
    R (tapeOracle y) (fun s => num (w s) s) := by
  let F (s v : ℕ) := ∃ d < 2^s, ¬ seen y e 0 s d.testBit ∧ num d.testBit s = v
  have c : Check (tapeOracle y) (fun p => F p.unpair.1 p.unpair.2) := by
    unfold F
    apply Check.ex (twoPow .left)
    exact (seen_r (.const e) (.const 0) (projL .left) .right).not.and
      (Check.eq (num_num (fun _ => .right) (fun _ => projL .left) _) (projR .left))
  have h (s : ℕ) : F s (num (w s) s) := by
    obtain ⟨d,hd,p⟩ := bit_cover (w s) s
    exact ⟨d,hd,fun v => a s (stage_mem.mpr (seen_reads le_rfl _ _ p v)),num_eq p⟩
  apply least_output (F:=F) c h
  rintro s _ ⟨d,_,v,rfl⟩
  exact lex_iff.mp (b s d.testBit (fun t => v (stage_mem.mp t))) s

theorem RandomMinimum.leftCE (h : RandomMinimum y m) : LeftCE y m := by
  obtain ⟨_,K,c,u,l⟩ := h
  obtain ⟨e,he⟩ := c.stages
  obtain ⟨w,a,b,d,g,k⟩ := stage_minima he u l
  refine ⟨_,stage_digits_recursive a b,rfl,?_,?_⟩
  · intro s t hst
    exact (trunc_le (lex_iff.mp (d s t hst) s)).trans (trunc_mono _ hst)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨i,hi⟩ := ((trunc_tendsto m).eventually (lt_mem_nhds hr)).exists
    filter_upwards [k i,eventually_ge_atTop i] with s hs hsi
    change r < trunc (w s) s
    exact lt_of_lt_of_le (show r < trunc m i from hi)
      ((trunc_le hs.ge).trans (trunc_mono _ hsi))
  intro r hr
  exact Eventually.of_forall fun s =>
    lt_of_le_of_lt ((trunc_le (lex_iff.mp (g s) s)).trans (trunc_scalar m s)) hr

end
end FirstJump.Minima
