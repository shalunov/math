import IUGregoryActualAtomFreshSlotCertified
import IUGregoryActualBoundedRunChart
import IUGregoryActualBoundedStrongCutTransport
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

def freshAbsoluteIndex (base i : ℕ) : ℕ := if i<base then i else i+1

namespace DeltaFormula

/-- The whole shift map uses the fixed free-slot boundary, not a
binder-depth field. Individual actual pair rows are certified
by the bounded numerical rule. -/
def freshAbsoluteGraphRowF : DeltaFormula 3 :=
  bindActualPair 2 (fun up old new =>
    (DeltaFormula.equal old (up 1)).and (freshArgumentNumeralF.relabelSlots ![up 0,old,new]))

theorem realize_freshAbsoluteGraphRowF {D : Type u} (R : D→D→Prop) (base x row : D) :
    freshAbsoluteGraphRowF.realize R ![base,x,row] ↔
      ∃ y,ModelsSetPair R row x y ∧ freshArgumentNumeralF.realize R ![base,x,y] := by
  unfold freshAbsoluteGraphRowF
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun old new=>old=x ∧ freshArgumentNumeralF.realize R ![base,old,new]) ?_).trans ?_
  · intro ss old rr new
    simp only [DeltaFormula.realize,realize_relabelSlots,Fin.snoc_castSucc,Fin.snoc_last]
    have e : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![base,x,row] : Fin 3→D) ss) old) rr) new ∘
        ![(0:Fin 3).castSucc.castSucc.castSucc.castSucc,(Fin.last 4).castSucc.castSucc,Fin.last 6] =
          ![base,old,new] := by
      funext i
      fin_cases i <;> simp [Function.comp_apply]
    rw [e]
    rfl
  · constructor
    · rintro ⟨old,new,hPair,rfl,h⟩
      exact ⟨new,hPair,h⟩
    · rintro ⟨new,hPair,h⟩
      exact ⟨x,new,hPair,rfl,h⟩

end DeltaFormula

/-- One actual raw set graph of the complete numeral argument
map. Bounded strong collection is over the literal omega object;
all graph rows originate at one actual input numeral. -/
theorem OmegaStandard.actual_fresh_absolute_graph
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (base : ℕ) :
    ∃ graph,ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) graph := by
  let R := rawMem E
  let q := DeltaFormula.freshAbsoluteGraphRowF
  have rowRead (x p : ℕ) : q.realize R (Fin.append (![nums base] : Fin 1→ℕ) ![x,p]) ↔
      ∃ y,ModelsSetPair R p x y ∧ DeltaFormula.freshArgumentNumeralF.realize R ![nums base,x,y] := by
    have assignment : Fin.append (![nums base] : Fin 1→ℕ) ![x,p] = ![nums base,x,p] := by
      funext i
      fin_cases i <;> rfl
    rw [assignment]
    exact DeltaFormula.realize_freshAbsoluteGraphRowF R (nums base) x p
  have cover (x : ℕ) (hx : R x omega) : ∃ p,q.realize R (Fin.append (![nums base] : Fin 1→ℕ) ![x,p]) := by
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    obtain ⟨p,hP⟩ := pair (nums i) (nums (freshAbsoluteIndex base i))
    exact ⟨p,(rowRead (nums i) p).mpr ⟨_,hP,
      (DeltaFormula.realize_freshArgumentNumeralF H ext base i _).mpr rfl⟩⟩
  obtain ⟨graph,hCover,hOnly⟩ := collects_strongly_bounded_tuple_of_collection_and_separation
    R coll sep 1 q ![nums base] omega cover
  refine ⟨graph,?_ ,?_⟩
  · intro i
    obtain ⟨p,hP,hQ⟩ := hCover (nums i) ((H.2.2 _).mpr ⟨i,rfl⟩)
    obtain ⟨y,hPair,hRead⟩ := (rowRead (nums i) p).mp hQ
    have e := (DeltaFormula.realize_freshArgumentNumeralF H ext base i y).mp hRead
    exact ⟨p,hP,by rw [e] at hPair; exact hPair⟩
  · intro p hp
    obtain ⟨x,hx,hQ⟩ := hOnly p hp
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    obtain ⟨y,hPair,hRead⟩ := (rowRead (nums i) p).mp hQ
    have e := (DeltaFormula.realize_freshArgumentNumeralF H ext base i y).mp hRead
    exact ⟨i,by rw [e] at hPair; exact hPair⟩

theorem ModelsIndexGraph.runValue_iff {D : Type u} {I : Type v} {R : D→D→Prop}
    {inputs outputs : I→D} {g : D} (h : ModelsIndexGraph R inputs outputs g)
    (inj : Injective inputs) (i : I) (out : D) :
    RawRunValue R g (inputs i) out ↔ out=outputs i := by
  constructor
  · rintro ⟨row,hr,hPair⟩
    obtain ⟨j,hJ⟩ := h.2 row hr
    obtain ⟨key,e⟩ := hPair.components_unique hJ
    have ij := inj key
    exact e.trans (congrArg outputs ij.symm)
  · rintro rfl
    exact h.1 i

theorem ModelsIndexGraph.runOn_numeral_arity
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega k g : ℕ} {outputs : Fin k→ℕ}
    (h : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i) outputs g)
    (H : OmegaStandard E nums omega) : RawRunGraphOn (rawMem E) (nums k) g := by
  constructor
  · intro p hp
    obtain ⟨i,hP⟩ := h.2 p hp
    exact ⟨nums i,outputs i,H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩,hP⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hx
    exact ⟨outputs ⟨i,hi⟩,h.1 ⟨i,hi⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_fresh_absolute_graph
#print axioms InvariantsUniversality.GregoryFragment.ModelsIndexGraph.runValue_iff
