import IUGregoryActualFreshMappedWholeRun
import IUGregoryActualSemanticReadBank

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawFreshTheoryParameters {D : Type u} (R : D→D→Prop)
    (param oldPar oldWidth newWidth runPar : D) : Prop :=
  ∃ middle tail,ModelsSetPair R param oldPar middle ∧
    ModelsSetPair R middle oldWidth tail ∧ ModelsSetPair R tail newWidth runPar

namespace DeltaFormula

private theorem actualReadFive {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 5) (a b c d e : Fin n) (t : Fin n→D) :
    (q.relabelSlots ![a,b,c,d,e]).realize R t ↔ q.realize R ![t a,t b,t c,t d,t e] := by
  rw [realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d,e] : Fin 5→Fin n) = ![t a,t b,t c,t d,t e] by
    funext i
    fin_cases i <;> simp [Function.comp_apply]]

private theorem actualReadFour {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 4) (a b c d : Fin n) (t : Fin n→D) :
    (q.relabelSlots ![a,b,c,d]).realize R t ↔ q.realize R ![t a,t b,t c,t d] := by
  rw [realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d] : Fin 4→Fin n) = ![t a,t b,t c,t d] by
    funext i
    fin_cases i <;> simp [Function.comp_apply]]

def freshTheoryBodyF {n : ℕ} (oldQ : DeltaFormula 5)
    (oldPar oldWidth newWidth runPar width out witness cert : Fin n) : DeltaFormula n :=
  ((DeltaFormula.equal width newWidth).and
    (bindActualPair witness (fun up x tail=>
      bindActualPair tail (fun lift y z=>
        let a := lift ∘ up
        ((oldQ.relabelSlots ![a oldPar,a oldWidth,lift x,y,z]).and
          ((rawRunResultF freshMappedSyntaxInstructionF).relabelSlots
            ![a runPar,lift x,a out,a cert]))))))

theorem realize_freshTheoryBodyF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (oldQ : DeltaFormula 5) (oldPar oldWidth newWidth runPar width out witness cert : Fin n)
    (t : Fin n→D) :
    (freshTheoryBodyF oldQ oldPar oldWidth newWidth runPar width out witness cert).realize R t ↔
      t width=t newWidth ∧
      ∃ x tail y z,ModelsSetPair R (t witness) x tail ∧ ModelsSetPair R tail y z ∧
        oldQ.realize R ![t oldPar,t oldWidth,x,y,z] ∧
        (rawRunResultF freshMappedSyntaxInstructionF).realize R ![t runPar,x,t out,t cert] := by
  simp only [freshTheoryBodyF,DeltaFormula.realize]
  refine and_congr_right' ?_
  let check (x y z : D) : Prop :=
    oldQ.realize R ![t oldPar,t oldWidth,x,y,z] ∧
      (rawRunResultF freshMappedSyntaxInstructionF).realize R ![t runPar,x,t out,t cert]
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun x tail=>
    ∃ y z,ModelsSetPair R tail y z ∧ check x y z) ?_).trans ?_
  · intro ss x rr tail
    refine (realize_bindActualPair_of_exactRead R _ _ _ (check x) ?_).trans ?_
    · intro ss' y rr' z
      simp only [check,DeltaFormula.realize,actualReadFive,actualReadFour,Function.comp_apply,
        Fin.snoc_castSucc,Fin.snoc_last]
    · rw [Fin.snoc_last]
  · constructor
    · rintro ⟨x,tail,hW,y,z,hTail,hQ,hRun⟩
      exact ⟨x,tail,y,z,hW,hTail,hQ,hRun⟩
    · rintro ⟨x,tail,y,z,hW,hTail,hQ,hRun⟩
      exact ⟨x,tail,hW,y,z,hTail,hQ,hRun⟩

/-- One literal admissible Σ₁ specification for all lifted
physical roots of the original admissible theory. Width is
checked on the actual new arity numeral. -/
def actualFreshTheoryF (oldQ : DeltaFormula 5) : DeltaFormula 5 :=
  bindActualPair 0 (fun a oldPar middle=>
    bindActualPair middle (fun b oldWidth tail=>
      bindActualPair tail (fun c newWidth runPar=>
        let original := c ∘ b ∘ a
        freshTheoryBodyF oldQ ((c ∘ b) oldPar) (c oldWidth) newWidth runPar
          (original 1) (original 2) (original 3) (original 4))))

theorem realize_actualFreshTheoryF {D : Type u} (R : D→D→Prop)
    (oldQ : DeltaFormula 5) {param oldPar oldWidth newWidth runPar : D}
    (hParam : RawFreshTheoryParameters R param oldPar oldWidth newWidth runPar)
    (width out witness cert : D) :
    (actualFreshTheoryF oldQ).realize R ![param,width,out,witness,cert] ↔
      width=newWidth ∧
      ∃ x tail y z,ModelsSetPair R witness x tail ∧ ModelsSetPair R tail y z ∧
        oldQ.realize R ![oldPar,oldWidth,x,y,z] ∧
        (rawRunResultF freshMappedSyntaxInstructionF).realize R ![runPar,x,out,cert] := by
  obtain ⟨middle,tail,hP,hM,hT⟩ := hParam
  unfold actualFreshTheoryF
  refine realize_bindActualPair_of_known_exact R _ _ _ hP _ ?_
  intro ss rr
  refine realize_bindActualPair_of_known_exact R _ _ _ hM _ ?_
  intro ss' rr'
  refine realize_bindActualPair_of_known_exact R _ _ _ hT _ ?_
  intro ss'' rr''
  rw [realize_freshTheoryBodyF]
  simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualFreshTheoryF
