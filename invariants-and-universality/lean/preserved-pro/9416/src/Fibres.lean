import Coverage
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.SmoothFiber9416

abbrev RawTagged9416Domain := FreeTwoNames × ℕ

def rawTagged9416Rel (p q : RawTagged9416Domain) : Prop :=
  freeTwoShiftOrbit p.1 q.1 ∧ p.2 = q.2

end InvariantsUniversality.SmoothFiber9416
/-!
Discharge the actual Borel/countable/equivalence side conditions of the
original printed raw witness. Ordinary Turing reducibility is the actual
singleton tape relation from the independently accepted arithmetic triple,
not the finite-jump equivalence substituted as the base.
-/
open Set Function MeasureTheory Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.SharpUpper

namespace InvariantsUniversality.SmoothFiber9416

theorem originalRaw_actualTapeDegreeSame_equivalence : Equivalence actualTapeDegreeSame :=
  ⟨fun _ => ⟨Nat.RecursiveIn.oracle _ rfl, Nat.RecursiveIn.oracle _ rfl⟩,
   fun h => ⟨h.2,h.1⟩,
   fun h k => ⟨physicalTapeReducesTo_trans h.1 k.1, physicalTapeReducesTo_trans k.2 h.2⟩⟩

theorem originalRaw_actualTapeDegreeSame_borel :
    MeasurableSet {p : Cantor × Cantor | actualTapeDegreeSame p.1 p.2} := by
  have hSwap : Measurable (fun p : Cantor × Cantor => (p.2,p.1)) :=
    measurable_snd.prodMk measurable_fst
  exact actualPhysicalTapeReducibility_borel.inter
    (actualPhysicalTapeReducibility_borel.preimage hSwap)

theorem originalRaw_actualTapeDegreeSame_countable (y : Cantor) :
    {x : Cantor | actualTapeDegreeSame x y}.Countable :=
  (actualTapeReducesTo_countable y).mono (fun _ h => h.1)

theorem originalRaw_freeTwoShiftOrbit_borel :
    MeasurableSet {p : FreeTwoNames × FreeTwoNames | freeTwoShiftOrbit p.1 p.2} := by
  let _ : Countable FreeTwo := freeTwoNames_index_countable
  have hLeft (g : FreeTwo) : Measurable (freeTwoLeftInput g) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply (g*k))
  have hEq : {p : FreeTwoNames × FreeTwoNames | freeTwoShiftOrbit p.1 p.2} =
      ⋃ g : FreeTwo, {p : FreeTwoNames × FreeTwoNames | freeTwoLeftInput g p.1 = p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, freeTwoShiftOrbit]
  rw [hEq]
  exact MeasurableSet.iUnion fun g =>
    measurableSet_eq_fun ((hLeft g).comp measurable_fst) measurable_snd

end InvariantsUniversality.SmoothFiber9416
/-!
The actual printed raw witness, not the alternative two-arm subtype.
W is F₂ binary names × ℕ, E is the original shift × natural equality, and
h is the actual native weak tape readout. The exponent coding covers every
ordinary Turing degree, not necessarily every exact tape.
-/
open Set Function MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.SharpUpper

namespace InvariantsUniversality.SmoothFiber9416

theorem rawTagged9416Rel_equivalence_actual : Equivalence rawTagged9416Rel :=
  ⟨fun p => ⟨freeTwoShiftOrbit_equivalence.refl p.1,rfl⟩,
   fun h => ⟨freeTwoShiftOrbit_equivalence.symm h.1,h.2.symm⟩,
   fun h k => ⟨freeTwoShiftOrbit_equivalence.trans h.1 k.1,h.2.trans k.2⟩⟩

theorem rawTagged9416Rel_borel_actual
    (hRaw : MeasurableSet {p : FreeTwoNames × FreeTwoNames | freeTwoShiftOrbit p.1 p.2}) :
    MeasurableSet {p : RawTagged9416Domain × RawTagged9416Domain | rawTagged9416Rel p.1 p.2} := by
  have hName : Measurable (fun p : RawTagged9416Domain × RawTagged9416Domain => (p.1.1,p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact (hName hRaw).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

abbrev rawTagged9416Forget_actual (p : RawTagged9416Domain) : Cantor :=
  rawWeakFreeTwoTape p.1

theorem rawTagged9416Fibre_countable_actual
    (hDegree : ∀ y : Cantor, {x : Cantor | actualTapeDegreeSame x y}.Countable) (y : Cantor) :
    {p : RawTagged9416Domain | actualTapeDegreeSame (rawTagged9416Forget_actual p) y}.Countable := by
  let D : Set Cantor := {x | actualTapeDegreeSame x y}
  have hC : ((rawWeakFreeTwoTape ⁻¹' D) ×ˢ (Set.univ : Set ℕ)).Countable :=
    ((hDegree y).preimage rawWeakFreeTwoTape_injective).prod Set.countable_univ
  apply hC.mono
  intro p hp
  exact And.intro hp (Set.mem_univ p.2)

theorem rawTagged9416Fibre_both_natural_reductions_actual [Countable FreeTwo]
    (hDegree : ∀ y : Cantor, {x : Cantor | actualTapeDegreeSame x y}.Countable) (y : Cantor) :
    let F := {p : RawTagged9416Domain // actualTapeDegreeSame (rawTagged9416Forget_actual p) y}
    (∃ f : F → ℕ, Measurable f ∧ ∀ p q, rawTagged9416Rel p.val q.val ↔ f p = f q) ∧
      (∃ f : ℕ → F, Measurable f ∧ ∀ n m, n = m ↔ rawTagged9416Rel (f n).val (f m).val) := by
  let F := {p : RawTagged9416Domain // actualTapeDegreeSame (rawTagged9416Forget_actual p) y}
  let _ : Countable F := (rawTagged9416Fibre_countable_actual hDegree y).to_subtype
  let S : Setoid F :=
    ⟨fun p q => rawTagged9416Rel p.val q.val,
      ⟨fun p => rawTagged9416Rel_equivalence_actual.refl p.val,
       fun h => rawTagged9416Rel_equivalence_actual.symm h,
       fun h k => rawTagged9416Rel_equivalence_actual.trans h k⟩⟩
  obtain ⟨code,hCode⟩ := exists_injective_nat (Quotient S)
  let out (p : F) := code (Quotient.mk S p)
  obtain ⟨x,hx⟩ := rawWeakFreeTwoTape_hits_every_actual_turing_degree y
  let back (n : ℕ) : F := ⟨(x,n),hx⟩
  refine ⟨⟨out, measurable_of_countable out, ?_⟩, ⟨back, measurable_of_countable back, ?_⟩⟩
  · intro p q
    exact ⟨fun h => congrArg code (Quotient.sound h), fun h => Quotient.exact (hCode h)⟩
  · intro n m
    exact ⟨fun h => ⟨freeTwoShiftOrbit_equivalence.refl x,h⟩, And.right⟩


end InvariantsUniversality.SmoothFiber9416
