import IUYuFixedGame
import IUYuDispatch
import IUYuHalting

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.Chapter8.YuRawCone8114

noncomputable def jumpAfter (c x : Tape) : Tape := jumpTape (join (x,c))

theorem measurable_jumpAfter (c : Tape) : Measurable (jumpAfter c) :=
  measurable_jumpTape.comp (join_continuous.measurable.comp
    (measurable_id.prodMk measurable_const))

theorem jumpAfter_degree (c x y : Tape) (h : actualTapeDegreeSame x y) :
    actualTapeDegreeSame (jumpAfter c x) (jumpAfter c y) :=
  ⟨jumpTape_mono (join_mono h.1 (ActualTuringLe.refl c)),
    jumpTape_mono (join_mono h.2 (ActualTuringLe.refl c))⟩

theorem jumpAfter_bounds (c x : Tape) :
    physicalTapeReducesTo c (jumpAfter c x) ∧
    physicalTapeReducesTo (jumpTape x) (jumpAfter c x) :=
  ⟨physicalTapeReducesTo_trans (join_projects x c).2 (le_jumpTape _),
   jumpTape_mono (join_projects x c).1⟩

theorem recursive_oracle_mono {x y : Tape} (h : physicalTapeReducesTo x y)
    {g : ℕ →. ℕ} (hg : Nat.RecursiveIn (tapeOracle x) g) :
    Nat.RecursiveIn (tapeOracle y) g := by
  obtain ⟨reader, hr⟩ := recursiveIn_denoted (tapeNat y) (f := physicalTapeOracle x) h
  obtain ⟨c, hc⟩ := recursiveIn_denoted (tapeNat x) (f := g) hg
  rw [← hc, ← denote_substOracle c reader hr]
  exact denote_recursiveIn _ _

/-- The finite names for a c.e. open at its original oracle. The final name
    rounds each stage's mass down at the stated common dyadic precision. -/
def StageNames (x : Tape) (V : Set Tape) : Prop :=
  ∃ (H : ℕ → ClopenCode) (D : ℕ → ℕ → ClopenCode) (L : ℕ → ℕ),
    (⋃ i, (H i).carrier) = V ∧ Monotone (fun i => (H i).carrier) ∧
    (∀ i j, i ≤ j → (D i j).carrier = (H j).carrier \ (H i).carrier) ∧
    ActualTotalRecursiveIn (tapeOracle x) (fun i => Encodable.encode (H i)) ∧
    ActualTotalRecursiveIn (tapeOracle x)
      (fun p => Encodable.encode (D p.unpair.1 p.unpair.2)) ∧
    ActualTotalRecursiveIn (tapeOracle x) L ∧
    ∀ i, (L i : ℝ) / splitScale i ≤ fairHaar.real (H i).carrier ∧
      fairHaar.real (H i).carrier ≤ (L i : ℝ) / splitScale i + 1 / splitScale i

def UpperName (b : Tape) (V : Set Tape) : Prop :=
  ∃ A : ℕ → ℕ, ActualTotalRecursiveIn (tapeOracle b) A ∧
    ∀ i, fairHaar.real V ≤ (A i : ℝ) / splitScale i ∧
      (A i : ℝ) / splitScale i ≤ fairHaar.real V + 1 / splitScale i

theorem combine_names {x t b : Tape} {V : Set Tape}
    (hx : physicalTapeReducesTo x b) (ht : physicalTapeReducesTo t b)
    (st : StageNames x V) (up : UpperName t V) : EffectiveOpen b V := by
  obtain ⟨H, D, L, hu, hm, hd, rh, rd, rl, hl⟩ := st
  obtain ⟨A, ra, ha⟩ := up
  exact ⟨H, D, A, L, hu, hm, hd, recursive_oracle_mono hx rh,
    recursive_oracle_mono hx rd, recursive_oracle_mono ht ra,
    recursive_oracle_mono hx rl, ha, hl⟩

/-- The game consequence for an open given by ordinary finite names and
    a numerical upper name. The two names may use different weaker oracles. -/
theorem fixed_cone_names {f : Tape → Tape} (hf : Measurable f)
    (hi : ∀ u v, actualTapeDegreeSame u v → actualTapeDegreeSame (f u) (f v))
    (hl : Law f) :
    ∃ c : Tape, ∀ b : Tape, physicalTapeReducesTo c b →
      ∀ V : Set Tape, StageNames b V → UpperName b V → fairHaar V ≤ ENNReal.ofReal (1/2) →
      ∃ y : Tape, actualTapeDegreeSame (f b) y ∧ y ∉ V := by
  obtain ⟨S,_,hc⟩ := fixed_cone hf hi hl
  let c := strategyCode S
  exact ⟨c, fun b hb V st up => hc b hb V
    (combine_names (ActualTuringLe.refl b) (ActualTuringLe.refl b) st up)⟩

/-- A recursively enumerated test on the given oracle, including the numerical
    bounds at every level. Its initial layer must cover every test failure. -/
def IsUniversalTest (x : Tape) (p : ℕ →. ℕ) : Prop :=
  Nat.RecursiveIn (tapeOracle x) p ∧
  (∀ n, fairHaar (oracleEnumeratedLevel p n) ≤ fairTestBudget n) ∧
  ∀ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) g →
    (∀ n, fairHaar (oracleEnumeratedLevel g n) ≤ fairTestBudget n) →
    (⋂ n, oracleEnumeratedLevel g n) ⊆ oracleEnumeratedLevel p 0

theorem first_layer_escape {x y : Tape} {p : ℕ →. ℕ}
    (hp : IsUniversalTest x p) (h : y ∉ oracleEnumeratedLevel p 0) :
    MartinLofRelative x y := by
  intro g hg hm
  by_contra! ha
  exact h (hp.2.2 g hg hm (mem_iInter.mpr ha))

theorem first_layer_budget {x : Tape} {p : ℕ →. ℕ} (hp : IsUniversalTest x p) :
    fairHaar (oracleEnumeratedLevel p 0) ≤ ENNReal.ofReal (1/2) := by
  refine (hp.2.1 0).trans_eq ?_
  simp [fairTestBudget, one_div, ENNReal.ofReal_inv_of_pos]

/-- These are the missing positive numerical inputs, separated from all maps
    in the three selection statements. -/
def FirstLayerInput : Prop :=
  ∀ x : Tape, ∃ p : ℕ →. ℕ, IsUniversalTest x p ∧ StageNames x (oracleEnumeratedLevel p 0)

def JumpMassInput : Prop :=
  ∀ (x : Tape) (p : ℕ →. ℕ), Nat.RecursiveIn (tapeOracle x) p →
    UpperName (jumpTape x) (oracleEnumeratedLevel p 0)

theorem B_implies_Y_of_numerics (tests : FirstLayerInput) (mass : JumpMassInput) :
    B → Y := by
  rintro ⟨f,hf,hi,hl⟩
  obtain ⟨S,_,hc⟩ := fixed_cone hf hi hl
  let c := strategyCode S
  apply first_program_total (f ∘ jumpAfter c) (hf.comp (measurable_jumpAfter c))
    (fun x y h => hi _ _ (jumpAfter_degree c x y h))
  intro x
  obtain ⟨p,hp,hst⟩ := tests x
  obtain ⟨hb,ht⟩ := jumpAfter_bounds c x
  have hx := physicalTapeReducesTo_trans (le_jumpTape x) ht
  have ho := combine_names hx ht hst (mass x p hp.1)
  obtain ⟨y,hy,ha⟩ := hc _ hb _ ho (first_layer_budget hp)
  exact ⟨y,hy,first_layer_escape hp ha⟩

end InvariantsUniversality.Chapter8.YuRawCone8114
