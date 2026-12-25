module
public import CycleGuestBasis
public import CycleIteration
public import FiniteBorelPaletteReaderExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 180

open KunenBorel

/-! §16.2.6, lines 2937–2954. The first letter coordinate is the
given adic image. Only the second, Cantor-valued coordinate is
used to decode the table of guest words. -/

abbrev Tags (C : Type) := C × Cantor

abbrev tagValue (C : Type) : Tags C → C := Prod.fst
abbrev Paired (C : Type) [AddCommGroup C] := ↥(records (tagValue C))

variable {K C E Y : Type} [AddCommGroup C] [AddCommGroup E] {n : ℕ}

theorem paired_represents (d : Y → E) {s : E → Y} (hs : RightInverse s d)
    (b : Form n C E) (hb : Represents K b)
    (R : (Fin (n+1) → Cantor) → Y →₀ ℚ)
    (hR : ∀ X : Fin (n+1) → Type, (∀ i, #(X i) ≤ #K) →
      ∀ G : (∀ i, X i) → Y →₀ ℚ, ∃ l : ∀ i, X i ↪ Cantor,
        ∀ z, R (fun i => l i (z i)) = G z) :
    Represents K (pairedForm (tagValue C) d b
      (fun z => repair d s (R (fun i => (z i).2)) (b (fun i => (z i).1)))
      (fun _ => repair_mem hs _ _)) := by
  intro A _ hA f
  obtain ⟨a,ha⟩ := hb A hA ((adicProj d).compMultilinearMap f)
  let B (i) := guestBasis (A i)
  let v (z : ∀ i, (B i).idx) := fun i => (B i).g (z i)
  obtain ⟨l,hl⟩ := hR (fun i => (B i).idx) (fun i => (B i).card.trans (hA i))
    (fun z => wordProj d (f (v z)))
  let t (i) (j : (B i).idx) : Tags C := (a i ((B i).g j), l i j)
  let e (i) := (B i).guestLift (tagValue C) (a i) (t i) (fun _ => rfl)
  let T (z : Fin (n+1) → Tags C) :=
    repair d s (R (fun i => (z i).2)) (b (fun i => (z i).1))
  have noRepair (z : ∀ i, (B i).idx) :
      T (fun i => t i (z i)) = wordProj d (f (v z)) := by
    change repair d s (R (fun i => l i (z i))) (b (fun i => a i (v z i))) = _
    rw [hl,ha]
    exact repair_of_mem s (f (v z)).property
  have matchWords (z : ∀ i, (B i).idx) :
      wordForm (tagValue C) T (fun i => e i (v z i)) = wordProj d (f (v z)) := by
    have eq (i) : e i (v z i) = letter (tagValue C) (t i (z i)) :=
      (B i).guestLift_g _ _ _ _ _
    rw [funext eq, wordForm_letter, noRepair]
  have everywhere := extend_on_multiples (fun i => (B i).g) (fun i => (B i).multiple)
    ((wordForm (tagValue C) T).compLinearMap e) ((wordProj d).compMultilinearMap f) matchWords
  exact ⟨e, fun x => Subtype.ext (Prod.ext (everywhere x) (ha x))⟩

variable [MeasurableSpace C] [StandardBorelSpace C]

scoped instance tagOrder (C : Type) [MeasurableSpace C] [StandardBorelSpace C] :
    LinearOrder (Tags C) :=
  LinearOrder.lift' (embeddingReal (Tags C)) (measurableEmbedding_embeddingReal _).injective

scoped instance tagInhabited (C : Type) [AddCommGroup C] : Inhabited (Tags C) :=
  ⟨0, default⟩

theorem tags_lt (C : Type) [MeasurableSpace C] [StandardBorelSpace C] :
    MeasurableSet {p : Tags C × Tags C | p.1 < p.2} :=
  ((measurable_embeddingReal _).comp measurable_fst |>.prodMk
    ((measurable_embeddingReal _).comp measurable_snd))
      (measurableSet_lt measurable_fst measurable_snd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2})

set_option maxHeartbeats 260000 in
/-- The complete rational-record step, with the preceding adic form as input.
The returned map is fixed before the guest groups or guest form are specified. -/
theorem rational_records [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace Y] [StandardBorelSpace Y] [LinearOrder Y] [Inhabited Y]
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    {d : Y → E} {s : E → Y} (hs : RightInverse s d)
    (md : Measurable d) (ms : Measurable s)
    (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (ha : Measurable (fun p : E × E => p.1 + p.2)) (hn : Measurable (fun a : E => -a))
    (adic : FixedForm K n C E) : FixedForm K n (Paired C) (records d) := by
  obtain ⟨b,mb,hb⟩ := adic
  let _ : StandardBorelSpace (Y →₀ ℚ) := codedFinsupp_standardBorel hy
  obtain ⟨R,mR,hR⟩ := finite_borel_palette_reader hk hkc hK n (Y →₀ ℚ)
  let T (z : Fin (n+1) → Tags C) :=
    repair d s (R (fun i => (z i).2)) (b (fun i => (z i).1))
  have mX : Measurable (fun z : Fin (n+1) → Tags C => fun i => (z i).2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have mC : Measurable (fun z : Fin (n+1) → Tags C => fun i => (z i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have mh := (repair_measurable md ms hy ha hn).comp
    ((mR.comp mX).prodMk (mb.comp mC))
  have mT : Measurable T := mh
  have ok (z : Fin (n+1) → Tags C) : (T z, b (fun i => (z i).1)) ∈ records d :=
    repair_mem hs (R (fun i => (z i).2)) (b (fun i => (z i).1))
  refine ⟨pairedForm (tagValue C) d b T ok, ?_, ?_⟩
  · exact pairedForm_measurable hy (tagValue C) d (b := b) mb (T := T) mT ok
  · exact paired_represents d hs b hb R hR

#print axioms paired_represents
#print axioms tags_lt
#print axioms rational_records

end
end InvariantsUniversality.BorelCycles
