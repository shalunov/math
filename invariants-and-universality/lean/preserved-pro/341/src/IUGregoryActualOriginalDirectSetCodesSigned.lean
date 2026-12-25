import IUGregoryActualCanonicalDirectSetTruth
import IUGregoryActualDirectParserPhysicalSchema
import IUGregoryActualOriginalAddressEqualityTape

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

theorem RawBank.HasTrueSupport.codes0 {D : RawBank} (h : D.HasTrueSupport) (n : ℕ) :
    D.Codes 0 (supportTruth n) := by
  refine .neg (j:=1) ?_ (.existsOne (j:=2) ?_ (.neg (j:=3) ?_ (.equal ?_)))
  · exact h n (0:Fin 4)
  · exact h n (1:Fin 4)
  · exact h (n+1) (2:Fin 4)
  · exact h (n+1) (3:Fin 4)

/-- Code soundness on every actual carrier, not just a Borel Nat
tape. This binds the very same decoder used by both countable tables
to the original, possibly uncountable model. -/
theorem TypedDirectSetCode.rawCodes_signed
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all base d x : ℕ}
    (h : TypedDirectSetCode (E:=E) nums atom neg binder all base d x)
    {D : RawBank} (hP : D.ValidDirectParser E nums atom neg binder all) :
    ∃ p : Formula (base+d), D.Codes (x+4) p ∧
      ∀ (X : Type u) (I : RelationTape X) (t : Fin (base+d)→X) (b : Bool),
        (b=true ↔ p.realize I t) →
        DirectSetTruth (E:=E) nums atom neg binder all base I d x t b := by
  induction h with
  | @atomNode d x k sym e hA =>
    exact ⟨.relation sym e,.relation ((hP.2 _ x).1 k sym e hA),
      fun _ _ _ _ hb=>.atomNode hA hb⟩
  | @negNode d x a hp _ ih =>
    obtain ⟨p,hC,hp'⟩ := ih
    refine ⟨p.neg,.neg ((hP.2 _ x).2.1 a hp) hC,fun X I t b hb=>?_⟩
    cases b
    · have h : p.realize I t := by
        by_contra hn
        exact Bool.false_ne_true (hb.mpr hn)
      exact .negNode hp (hp' X I t true ⟨fun _=>h,fun _=>rfl⟩)
    · have hn := hb.mp rfl
      exact .negNode hp (hp' X I t false ⟨fun e=>False.elim (Bool.false_ne_true e),
        fun e=>False.elim (hn e)⟩)
  | @binderNode d x a hp hT ih =>
    obtain ⟨p,hC,hp'⟩ := ih
    refine ⟨p.existsOne,.existsOne ((hP.2 _ x).2.2.1 a hp) hC,fun X I t b hb=>?_⟩
    cases b
    · refine .binderNo hp (fun y=>hp' X I (Fin.snoc t y) false ?_) hT
      exact ⟨fun e=>False.elim (Bool.false_ne_true e),fun hy=>hb.mpr ⟨y,hy⟩⟩
    · obtain ⟨y,hy⟩ := hb.mp rfl
      exact .binderYes hp (hp' X I (Fin.snoc t y) true ⟨fun _=>hy,fun _=>rfl⟩)
  | @allNode d x c hp hT ih =>
    obtain ⟨hD,hKids⟩ := (hP.2 (base+d) x).2.2.2.1 c hp
    let Ch := {i // rawMem E i c}
    have chooseChild (j : Ch) := ih j.val j.property
    let parsed (j : Ch) := Classical.choose (chooseChild j)
    have trueChild (j : Ch) := Classical.choose_spec (chooseChild j)
    let p (j : ℕ) : Formula (base+d) := if hj : rawMem E j c
      then parsed ⟨j,hj⟩ else RawBank.supportTruth _
    have code (j : ℕ) : D.Codes (D.conjunct (base+d) (x+4) j) (p j) := by
      by_cases hj : rawMem E j c
      · rw [hKids j,ite_eq_left hj]
        simpa only [p,dite_eq_left hj] using (trueChild ⟨j,hj⟩).1
      · rw [hKids j,ite_eq_right hj]
        simpa only [p,dite_eq_right hj] using hP.1.codes0 (base+d)
    have live (j : ℕ) (hj : rawMem E j c) (X : Type u) (I : RelationTape X)
        (t : Fin (base+d)→X) (b : Bool) (hb : b=true ↔ (p j).realize I t) :
        DirectSetTruth (E:=E) nums atom neg binder all base I d j t b :=
      (trueChild ⟨j,hj⟩).2 X I t b (by simpa only [p,dite_eq_left hj] using hb)
    refine ⟨.conjunction p,.conjunction hD code,fun X I t b hb=>?_⟩
    cases b
    · have hn : ¬ ∀ j, (p j).realize I t := fun h=>Bool.false_ne_true (hb.mpr h)
      push Not at hn
      obtain ⟨j,hj⟩ := hn
      have hmem : rawMem E j c := by
        by_contra h
        exact hj (by simpa only [p,dite_eq_right h] using RawBank.supportTruth_true I (base+d) t)
      exact .allNo hp hmem (live j hmem X I t false
        ⟨fun e=>False.elim (Bool.false_ne_true e),fun e=>False.elim (hj e)⟩) hT
    · exact .allYes hp (fun j hj=>live j hj X I t true ⟨fun _=>hb.mp rfl j,fun _=>rfl⟩)

/-- The Nat specialization uses the same checked table semantics, no
separate physical induction or duplicate signed evaluator. -/
theorem TypedDirectSetCode.signedTruth_from_rawParser
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all base d x : ℕ}
    (h : TypedDirectSetCode (E:=E) nums atom neg binder all base d x)
    {D : RawBank} (hP : D.ValidDirectParser E nums atom neg binder all)
    {I : RelationTape ℕ} {T : RawTruth} (hT : D.validTruth I T) (t : Fin (base+d)→ℕ) :
    DirectSetTruth (E:=E) nums atom neg binder all base I d x t (T (base+d) (x+4) t) := by
  obtain ⟨p,hCode,hTruth⟩ := TypedDirectSetCode.rawCodes_signed.{0} h hP
  exact hTruth ℕ I t _ (D.validTruth_correct I T hT hCode t)

end InvariantsUniversality.GregoryFragment
