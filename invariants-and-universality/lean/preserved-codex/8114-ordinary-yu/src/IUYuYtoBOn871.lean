import IU864RawRelativeOn871
import PrintedRawUltrafilterFlip845

/-! # Yu's Borel selection problem, (Y) → (B) only

InvariantChoice.tex, inv:t:yu. All tapes, word names, evaluator sections,
fair budgets and degrees below are those of the imported results. -/

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word rawCylinder tapePrefix)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
  (ActualTotalRecursiveIn actualTapeDegreeSame physicalTapeReducesTo physicalTapeOracle
   physicalTapeReducesTo_trans)
open InvariantsUniversality.JPCube (fairHaar)

/-- Zero marks registered words. The entire sequence of levels fits on one tape. -/
noncomputable def registrationTape (registered : ℕ → ℕ → Prop) : Tape := by
  classical
  exact fun p => if registered (Nat.unpair p).1 (Nat.unpair p).2 then false else true

/-- On input ⟨n,i⟩, minimize over dummy j with reader(⟨n,i⟩) = 0.
Pairing forces this search to terminate before the left projection returns i. -/
def registrationProgram (reader : Expr) : Expr :=
  .comp .left (.pair .right (.mu (.comp reader .left)))

theorem registration_program (registered : ℕ → ℕ → Prop) {x : Tape}
    (hx : physicalTapeReducesTo (registrationTape registered) x) :
    ∃ reader : Expr,
      denote (tapeNat x) reader = physicalTapeOracle (registrationTape registered) ∧
      Nat.RecursiveIn (tapeOracle x) (denote (tapeNat x) (registrationProgram reader)) ∧
      ∀ n i k : ℕ, k ∈ denote (tapeNat x) (registrationProgram reader) (Nat.pair n i) ↔
        registered n i ∧ k = i := by
  obtain ⟨reader, hr⟩ := recursiveIn_denoted (tapeNat x)
    (f := physicalTapeOracle (registrationTape registered)) hx
  refine ⟨reader, hr, denote_recursiveIn (tapeNat x) _, ?_⟩
  intro n i k
  have left (a b z : ℕ) : Evaluates (tapeNat x) .left (Nat.pair a b) z ↔ z = a := by
    simp only [evaluates_denote, denote, Nat.unpair_pair, Part.mem_some_iff]
  have right (z : ℕ) : Evaluates (tapeNat x) .right (Nat.pair n i) z ↔ z = i := by
    simp only [evaluates_denote, denote, Nat.unpair_pair, Part.mem_some_iff]
  have readZero : Evaluates (tapeNat x) reader (Nat.pair n i) 0 ↔ registered n i := by
    rw [evaluates_denote, hr]
    by_cases h : registered n i <;>
      simp [physicalTapeOracle, registrationTape, h, Bool.toNat]
  have test (j : ℕ) : Evaluates (tapeNat x) (.comp reader .left)
      (Nat.pair (Nat.pair n i) j) 0 ↔ registered n i := by
    rw [evaluates_comp]
    constructor
    · rintro ⟨z, hz, hp⟩
      rw [(left _ _ _).mp hz] at hp
      exact readZero.mp hp
    · exact fun h => ⟨Nat.pair n i, (left _ _ _).mpr rfl, readZero.mpr h⟩
  rw [← evaluates_denote, registrationProgram, evaluates_comp]
  constructor
  · rintro ⟨q, hq, hk⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := evaluates_pair_iff.mp hq
    exact ⟨(test v).mp (evaluates_mu.mp hv).1, ((left u v k).mp hk).trans ((right u).mp hu)⟩
  · rintro ⟨h, hk⟩
    subst k
    refine ⟨Nat.pair i 0, evaluates_pair_iff.mpr ⟨i, 0, (right i).mpr rfl, ?_, rfl⟩,
      (left i 0 i).mpr rfl⟩
    exact evaluates_mu.mpr ⟨(test 0).mpr h, fun j hj => (Nat.not_lt_zero j hj).elim⟩

/-- Register exactly the names of cylinders contained in each open set.
Invalid natural-number names are never registered. -/
def cylinderRegister (U : ℕ → Set Tape) (n i : ℕ) : Prop :=
  ∃ w : Word, Encodable.encode w = i ∧ rawCylinder w ⊆ U n

theorem openLevels_exact (U : ℕ → Set Tape) (ho : ∀ n, IsOpen (U n))
    {f : ℕ →. ℕ}
    (hf : ∀ n i k : ℕ, k ∈ f (Nat.pair n i) ↔ cylinderRegister U n i ∧ k = i)
    (n : ℕ) : oracleEnumeratedLevel f n = U n := by
  ext y
  constructor
  · rintro ⟨i, w, hw, hy⟩
    obtain ⟨⟨v, hv, hsub⟩, he⟩ := (hf n i _).mp hw
    have h : w = v := Encodable.encode_injective (he.trans hv.symm)
    exact hsub (h ▸ hy)
  · intro hy
    obtain ⟨m, _, hsub⟩ := InvariantsUniversality.JPCube.exists_prefix (ho n) hy 0
    let w := tapePrefix y m
    have he : rawCylinder w = PiNat.cylinder y m := rawCylinder_at y m
    refine ⟨Encodable.encode w, w, (hf _ _ _).mpr ⟨⟨w, rfl, ?_⟩, rfl⟩, ?_⟩
    · rwa [he]
    · rw [he]
      exact PiNat.self_mem_cylinder _ _

/-- One sequence of covers and one tape for A, chosen before x.
Only the implementing index e is allowed to depend on the reduction to x. -/
theorem fixedNull_code (A : Set Tape) (hA : MeasurableSet A) (h0 : fairHaar A = 0) :
    ∃ U : ℕ → Set Tape,
      (∀ n, A ⊆ U n ∧ IsOpen (U n) ∧ fairHaar (U n) < fairTestBudget n) ∧
      ∀ x : Tape, physicalTapeReducesTo (registrationTape (cylinderRegister U)) x →
        ∃ e : ℕ, Nat.RecursiveIn (tapeOracle x) (denote (tapeNat x) (exprAt e)) ∧
          ∀ n, oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n = U n ∧
            Prod.mk x ⁻¹' actualTestLevel e n = U n := by
  have covers (n : ℕ) : ∃ V : Set Tape, A ⊆ V ∧ IsOpen V ∧ fairHaar V < fairTestBudget n := by
    have hlt : fairHaar A < fairTestBudget n := by
      rw [h0, fairTestBudget]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    exact Measure.OuterRegular.outerRegular hA _ hlt
  choose U hsub ho hmass using covers
  refine ⟨U, fun n => ⟨hsub n, ho n, hmass n⟩, ?_⟩
  intro x hx
  obtain ⟨reader, _, hc, hout⟩ := registration_program (cylinderRegister U) hx
  refine ⟨exprIndex (registrationProgram reader), ?_, ?_⟩
  · rwa [exprAt_index]
  intro n
  rw [actualTestLevel_section_exact, exprAt_index]
  exact ⟨openLevels_exact U ho hout n, openLevels_exact U ho hout n⟩

theorem fixedNull_avoided (A : Set Tape) (hA : MeasurableSet A) (h0 : fairHaar A = 0) :
    ∃ a : Tape, ∀ x : Tape, physicalTapeReducesTo a x →
      ∀ y : Tape, MartinLofRelative x y → y ∉ A := by
  obtain ⟨U, hU, code⟩ := fixedNull_code A hA h0
  refine ⟨registrationTape (cylinderRegister U), ?_⟩
  intro x hx y hr hy
  obtain ⟨e, he, levels⟩ := code x hx
  obtain ⟨n, hn⟩ := hr _ he (fun n => by rw [(levels n).1]; exact (hU n).2.2.le)
  rw [(levels n).1] at hn
  exact hn ((hU n).1 hy)

open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)

/- A common upper bound and invariance under finite changes, proved in the
   same recursion calculus as the relative tests. -/
private theorem yuExt {O : Set (ℕ →. ℕ)} {f g : ℕ →. ℕ}
    (h : Nat.RecursiveIn O f) (e : ∀ n, f n = g n) : Nat.RecursiveIn O g :=
  (funext e : f = g) ▸ h

private theorem yuConst {O : Set (ℕ →. ℕ)} (k : ℕ) :
    ActualTotalRecursiveIn O (fun _ => k) := by
  induction k with
  | zero => exact Nat.RecursiveIn.zero
  | succ k ih =>
    apply yuExt (Nat.RecursiveIn.comp Nat.RecursiveIn.succ ih)
    intro n
    exact Part.bind_some k (fun m => Part.some (m+1))

private theorem yuPair {O : Set (ℕ →. ℕ)} (k : ℕ) :
    ActualTotalRecursiveIn O (fun n => Nat.pair k n) := by
  have hid : ActualTotalRecursiveIn O (fun n => n) := by
    apply yuExt (Nat.RecursiveIn.pair (O:=O) Nat.RecursiveIn.left Nat.RecursiveIn.right)
    intro n
    simp [Seq.seq, Functor.map, Nat.pair_unpair]
  apply yuExt (Nat.RecursiveIn.pair (yuConst k) hid)
  intro n
  simp [Seq.seq, Functor.map]

theorem tape_cones_meet (a b : Tape) :
    ∃ z : Tape, physicalTapeReducesTo a z ∧ physicalTapeReducesTo b z := by
  let z : Tape := fun n => if n.unpair.1 = 0 then a n.unpair.2 else b n.unpair.2
  have read : physicalTapeReducesTo z z := Nat.RecursiveIn.oracle _ rfl
  refine ⟨z, ?_, ?_⟩
  · apply yuExt (Nat.RecursiveIn.comp read (yuPair 0))
    intro n
    refine (Part.bind_some (Nat.pair 0 n) (physicalTapeOracle z)).trans ?_
    simp [physicalTapeOracle, z]
  · apply yuExt (Nat.RecursiveIn.comp read (yuPair 1))
    intro n
    refine (Part.bind_some (Nat.pair 1 n) (physicalTapeOracle z)).trans ?_
    simp [physicalTapeOracle, z]

/-- A fixed first bit may be prefixed to the computed tail. On input
    (0,n) the recursion starts at x 0 and step j reads tail bit j. -/
private theorem yuPrepend {x y : Tape}
    (ht : physicalTapeReducesTo (fun i => x (i+1)) y) : physicalTapeReducesTo x y := by
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle y}
  let step : ℕ →. ℕ := fun k => physicalTapeOracle x (k.unpair.2.unpair.1 + 1)
  have hs : Nat.RecursiveIn O step := by
    apply yuExt (Nat.RecursiveIn.comp ht (Nat.RecursiveIn.comp Nat.RecursiveIn.left
      Nat.RecursiveIn.right))
    intro n
    change ((Part.some n.unpair.2).bind (fun k => Part.some k.unpair.1)).bind
      (fun i => Part.some (x (i+1)).toNat) = _
    simp only [Part.bind_some]
    rfl
  have he (n : ℕ) :
      Nat.rec (motive:=fun _ => Part ℕ) (Part.some (x 0).toNat)
        (fun j v => v.bind (fun i => step (Nat.pair 0 (Nat.pair j i)))) n =
      Part.some (x n).toNat := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _ => Part ℕ) (Part.some (x 0).toNat)
        (fun j v => v.bind (fun i => step (Nat.pair 0 (Nat.pair j i)))) n).bind
        (fun i => step (Nat.pair 0 (Nat.pair n i))) = _
      rw [ih, Part.bind_some]
      simp [step, physicalTapeOracle]
  apply yuExt (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec (yuConst (x 0).toNat) hs)
    (yuPair 0))
  intro n
  simpa [Bind.bind, physicalTapeOracle] using he n

private theorem yuTailAgreement (N : ℕ) (x y : Tape) (h : ∀ i ≥ N, x i = y i) :
    physicalTapeReducesTo x y := by
  induction N generalizing x y with
  | zero =>
    rw [show x = y from funext fun i => h i (Nat.zero_le i)]
    exact Nat.RecursiveIn.oracle _ rfl
  | succ n ih =>
    have hy : physicalTapeReducesTo y y := Nat.RecursiveIn.oracle _ rfl
    have htail : physicalTapeReducesTo (fun i => y (i+1)) y := by
      apply yuExt (Nat.RecursiveIn.comp hy Nat.RecursiveIn.succ)
      intro i
      exact Part.bind_some (i+1) (physicalTapeOracle y)
    apply yuPrepend
    exact physicalTapeReducesTo_trans
      (ih (fun i => x (i+1)) (fun i => y (i+1)) (fun i hi => h (i+1) (Nat.succ_le_succ hi)))
      htail

theorem invariant_borel_fair_zero_one (A : Set Tape) (hA : MeasurableSet A)
    (hi : ∀ x y, actualTapeDegreeSame x y → (x ∈ A ↔ y ∈ A)) :
    fairHaar A = 0 ∨ fairHaar A = 1 := by
  apply finite_flip_zero_one A hA.nullMeasurableSet
  rintro g ⟨n, hn⟩
  ext x
  have e : ∀ i ≥ n, rawXor g x i = x i := by
    intro i h
    simp [rawXor, hn i h]
  exact hi (rawXor g x) x
    ⟨yuTailAgreement n _ _ e, yuTailAgreement n _ _ fun i h => (e i h).symm⟩

/-- For the numerical cone law only pointwise randomness of the output
    is needed. Invariance and Borelness of A give the zero–one alternative. -/
theorem yu_cone_law (g : Tape → Tape) (hr : ∀ x, MartinLofRelative x (g x))
    (A : Set Tape) (hA : MeasurableSet A)
    (hi : ∀ x y, actualTapeDegreeSame x y → (x ∈ A ↔ y ∈ A)) :
    (∃ a : Tape, ∀ x : Tape, physicalTapeReducesTo a x → x ∈ g ⁻¹' A) ↔
      fairHaar A = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    rcases invariant_borel_fair_zero_one A hA hi with hz | full
    · obtain ⟨a, ha⟩ := fixedNull_avoided A hA hz
      obtain ⟨x, ax, bx⟩ := tape_cones_meet a b
      exact (ha x ax (g x) (hr x) (hb x bx)).elim
    · exact full
  · intro full
    have hz : fairHaar Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr full
    obtain ⟨a, ha⟩ := fixedNull_avoided Aᶜ hA.compl hz
    refine ⟨a, fun x hx => ?_⟩
    exact not_not.mp (ha x hx (g x) (hr x))

/-- Original §8.11.4 (Y) → (B), for the very same map. The two map
    hypotheses are retained verbatim in the Borel degree-invariant witness. -/
theorem yu_Y_implies_B (g : Tape → Tape) (hg : Measurable g)
    (hd : ∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (g x) (g y))
    (hr : ∀ x, MartinLofRelative x (g x)) :
    Measurable g ∧
    (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (g x) (g y)) ∧
    ∀ A : Set Tape, MeasurableSet A →
      (∀ x y, actualTapeDegreeSame x y → (x ∈ A ↔ y ∈ A)) →
      ((∃ a : Tape, ∀ x : Tape, physicalTapeReducesTo a x → x ∈ g ⁻¹' A) ↔
        fairHaar A = 1) :=
  ⟨hg, hd, yu_cone_law g hr⟩

theorem yu_Y_implies_B_exists
    (Y : ∃ g : Tape → Tape, Measurable g ∧
      (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (g x) (g y)) ∧
      ∀ x, MartinLofRelative x (g x)) :
    ∃ f : Tape → Tape, Measurable f ∧
      (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (f x) (f y)) ∧
      ∀ A : Set Tape, MeasurableSet A →
        (∀ x y, actualTapeDegreeSame x y → (x ∈ A ↔ y ∈ A)) →
        ((∃ a : Tape, ∀ x : Tape, physicalTapeReducesTo a x → x ∈ f ⁻¹' A) ↔
          fairHaar A = 1) := by
  obtain ⟨g, hg, hd, hr⟩ := Y
  exact ⟨g, yu_Y_implies_B g hg hd hr⟩

end InvariantsUniversality.InvariantChoice.RelativeRandomness
