import IUGregoryLiteralPriorProductCompletionComparison
import IUGregoryActualGenericBorelHostPins

namespace InvariantsUniversality.GregoryCollapse
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe u v w x

variable {B : Type u} {C : Type v} {D : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

/-- Lift the name coordinatewise, without changing any Borel code. -/
def literalPositiveName (V : ℕ→ℕ→B) : ℕ→ℕ→PosetRO (PositiveBoolCondition B) :=
  fun i k => (literalPositiveCompletion B).fromValue (V i k)

theorem ForcesBorel_iff_map_orderIso (e : B ≃o C) (V : ℕ→ℕ→B) (A : Set ValueList) :
    ForcesBorel (fun i k => e (V i k)) A ↔ ForcesBorel V A := by
  constructor
  · intro h
    have h' := ForcesBorel.map (e.symm : CompleteLatticeHom C B) h
    change ForcesBorel (fun i k => e.symm (e (V i k))) A at h'
    simpa only [e.symm_apply_apply] using h'
  · exact ForcesBorel.map (e : CompleteLatticeHom B C)

theorem ForcesBorel_literalPositiveName (V : ℕ→ℕ→B) (A : Set ValueList) :
    ForcesBorel (literalPositiveName V) A ↔ ForcesBorel V A :=
  ForcesBorel_iff_map_orderIso (literalPositiveCompletion B).orderIso.symm V A

theorem literalRectangleCompletion_pairedName (H : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) (n k : ℕ) :
    (literalRectangleCompletion H).orderIso
      (pairedName (actualPosetROIndependentProduct (PositiveBoolCondition B) (PositiveBoolCondition C))
        (literalPositiveName V) (literalPositiveName W) n k) =
      pairedName H V W n k := by
  by_cases h : n % 2 = 0
  · simp only [pairedName,ite_eq_left h]
    exact literalRectangleCompletion_left H (V (n/2) k)
  · simp only [pairedName,ite_eq_right h]
    exact literalRectangleCompletion_right H (W (n/2) k)

theorem ForcesBorel_literalPairedPositiveName (H : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) (A : Set ValueList) :
    ForcesBorel
      (pairedName (actualPosetROIndependentProduct (PositiveBoolCondition B) (PositiveBoolCondition C))
        (literalPositiveName V) (literalPositiveName W)) A ↔
      ForcesBorel (pairedName H V W) A := by
  have eq := ForcesBorel_iff_map_orderIso (literalRectangleCompletion H).orderIso
    (pairedName (actualPosetROIndependentProduct (PositiveBoolCondition B) (PositiveBoolCondition C))
      (literalPositiveName V) (literalPositiveName W)) A
  simpa only [literalRectangleCompletion_pairedName] using eq.symm

/-- Exact original-code pinning comparison with ordinary product
forcing, for an arbitrary choice of the abstract independent
completion. Both evaluations of the *same* name and the same ground
point are transported. No Borel code or relation is changed. -/
theorem hostBooleanPinnedOn_iff_literalPositiveProduct
    {X : Type x} [MeasurableSpace X] (K : HostBorelCoding X)
    (H : IndependentBooleanProduct B B D) (E : X→X→Prop) (S : Set X) :
    HostBooleanPinnedOn K H E S ↔
      HostBooleanPinnedOn K
        (actualPosetROIndependentProduct (PositiveBoolCondition B) (PositiveBoolCondition B)) E S := by
  constructor
  · intro old V hV hPair
    let W (i k : ℕ) : B := (literalPositiveCompletion B).toValue (V i k)
    have eq : literalPositiveName W = V := by
      funext i k
      exact (literalPositiveCompletion B).fromValue_toValue (V i k)
    rw [← eq] at hV hPair
    obtain ⟨p,hp,pin⟩ := old W
      ((ForcesBorel_literalPositiveName W _).mp hV)
      ((ForcesBorel_literalPairedPositiveName H W W _).mp hPair)
    exact ⟨p,hp,by simpa only [eq] using (ForcesBorel_literalPositiveName W _).mpr pin⟩
  · intro old V hV hPair
    obtain ⟨p,hp,pin⟩ := old (literalPositiveName V)
      ((ForcesBorel_literalPositiveName V _).mpr hV)
      ((ForcesBorel_literalPairedPositiveName H V V _).mpr hPair)
    exact ⟨p,hp,(ForcesBorel_literalPositiveName V _).mp pin⟩

end InvariantsUniversality.GregoryCollapse

#print axioms InvariantsUniversality.GregoryCollapse.hostBooleanPinnedOn_iff_literalPositiveProduct
