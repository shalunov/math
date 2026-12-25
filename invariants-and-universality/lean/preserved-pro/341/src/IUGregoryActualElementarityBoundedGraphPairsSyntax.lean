import Mathlib.Tactic.FinCases
import IUGregoryActualNativeBoundedNatAdd
import IUGregoryActualUpperLiteralFiniteAtoms
import IUGregoryFiniteExpansionPairTheory

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem Formula.realize_finiteGraphPairs_arbitrary {D : Type u}
    (I : RelationTape D) (n : ℕ) (t : Fin (n+n)→D) :
    (Formula.finiteGraphPairs n).realize I t ↔
      ∀ i : Fin n,I 2 4 ![t (Fin.castAdd n i),t (Fin.natAdd n i)] := by
  have edge (a b : Fin (n+n)) : (Formula.finiteEdge a b).realize I t ↔ I 2 4 ![t a,t b] := by
    change I 2 4 (t ∘ ![a,b]) ↔ _
    have e : t ∘ ![a,b] = ![t a,t b] := by funext i; fin_cases i <;> rfl
    rw [e]
  change (∀ j : ℕ,(if h : j<n then Formula.finiteEdge (Fin.castAdd n ⟨j,h⟩) (Fin.natAdd n ⟨j,h⟩)
    else Formula.truthF).realize I t) ↔ _
  constructor
  · intro h j
    have v := h j.val
    rw [dif_pos j.isLt] at v
    exact (edge _ _).mp v
  · intro h j
    split
    · rename_i hj
      exact (edge _ _).mpr (h ⟨j,hj⟩)
    · exact Formula.realize_truthF I t

namespace DeltaFormula

/-- Test the one ordinary label-4 graph atom at an actual old
position. Its second argument is the real sum n+i, not the raw
integer code of the graph relation or a free ordinal parameter. -/
def rawActualGraphPairAtF {m : ℕ} (om z o two five n double source root proofs : Fin m) : DeltaFormula m :=
  bExists double (fun a target=>bExists (a proofs) (fun b cert=>
    (rawNatAddF ((b ∘ a) om) ((b ∘ a) n) ((b ∘ a) source) (b target) cert).and
      (rawLiteralFiniteAtomF ((b ∘ a) z) ((b ∘ a) root) ((b ∘ a) five) ((b ∘ a) two)
        [((b ∘ a) z,(b ∘ a) source),((b ∘ a) o,b target)])))

theorem realize_rawActualGraphPairAtF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    {m : ℕ} (om z o two five base double source root proofs : Fin m) (t : Fin m→ℕ) (hOm : t om=omega) :
    (rawActualGraphPairAtF om z o two five base double source root proofs).realize (rawMem E) t ↔
      ∃ target,rawMem E target (t double) ∧ ∃ cert,rawMem E cert (t proofs) ∧
        (rawNatAddF 0 1 2 3 4).realize (rawMem E) ![omega,t base,t source,target,cert] ∧
        ∃ g,RawAtomFrame (rawMem E) (t root) (t z) (t five) (t two) g ∧
          RawLiteralFiniteGraph (rawMem E) [(t z,t source),(t o,target)] g := by
  unfold rawActualGraphPairAtF
  simp only [realize_bExists,DeltaFormula.realize,realize_rawLiteralFiniteAtomF,
    Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,List.map_cons,List.map_nil]
  refine exists_congr (fun a=>and_congr_right' (exists_congr (fun cert=>and_congr_right' (and_congr_left' ?_))))
  have hOm' : (Fin.snoc (Fin.snoc t a) cert : Fin (m+2)→ℕ) om.castSucc.castSucc=omega := by
    simpa only [Fin.snoc_castSucc] using hOm
  rw [realize_rawNatAddF H ext _ _ _ _ _ _ hOm',realize_rawNatAddF H ext 0 1 2 3 4 _ rfl]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply] <;> rfl
      
def rawActualGraphPairsF {m : ℕ} (om z o two three five base double root proofs : Fin m) : DeltaFormula m :=
  bindActualPair root (fun a tag rows=>
    (DeltaFormula.equal tag (a three)).and
      ((bAll rows (fun b atom=>bExists ((b ∘ a) base) (fun c i=>
        rawActualGraphPairAtF ((c ∘ b ∘ a) om) ((c ∘ b ∘ a) z) ((c ∘ b ∘ a) o)
          ((c ∘ b ∘ a) two) ((c ∘ b ∘ a) five) ((c ∘ b ∘ a) base) ((c ∘ b ∘ a) double)
          i (c atom) ((c ∘ b ∘ a) proofs)))).and
       (bAll (a base) (fun b i=>bExists (b rows) (fun c atom=>
        rawActualGraphPairAtF ((c ∘ b ∘ a) om) ((c ∘ b ∘ a) z) ((c ∘ b ∘ a) o)
          ((c ∘ b ∘ a) two) ((c ∘ b ∘ a) five) ((c ∘ b ∘ a) base) ((c ∘ b ∘ a) double)
          (c i) atom ((c ∘ b ∘ a) proofs))))))

theorem realize_rawActualGraphPairsF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    {m : ℕ} (om z o two three five base double root proofs : Fin m) (t : Fin m→ℕ) (hOm : t om=omega) :
    (rawActualGraphPairsF om z o two three five base double root proofs).realize (rawMem E) t ↔
      ∃ rows,ModelsSetPair (rawMem E) (t root) (t three) rows ∧
        (∀ atom,rawMem E atom rows→∃ i,rawMem E i (t base) ∧
          (rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
            (![omega,t z,t o,t two,t five,t base,t double,i,atom,t proofs] : Fin 10→ℕ)) ∧
        ∀ i,rawMem E i (t base)→∃ atom,rawMem E atom rows ∧
          (rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
            (![omega,t z,t o,t two,t five,t base,t double,i,atom,t proofs] : Fin 10→ℕ) := by
  let R := rawMem E
  let Q (i atom : ℕ) :=
    (rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize R
      (![omega,t z,t o,t two,t five,t base,t double,i,atom,t proofs] : Fin 10→ℕ)
  have readQ (i atom : ℕ) := realize_rawActualGraphPairAtF H ext 0 1 2 3 4 5 6 7 8 9
    (![omega,t z,t o,t two,t five,t base,t double,i,atom,t proofs] : Fin 10→ℕ) rfl
  unfold rawActualGraphPairsF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag rows=>
    tag=t three ∧ (∀ atom,R atom rows→∃ i,R i (t base) ∧ Q i atom) ∧
      ∀ i,R i (t base)→∃ atom,R atom rows ∧ Q i atom) ?_).trans ?_
  · intro s tag r rows
    simp (disch := first | rfl | simpa only [Fin.snoc_castSucc,Function.comp_apply] using hOm) only [Q,R,readQ,DeltaFormula.realize,realize_bAll,realize_bExists,
      realize_rawActualGraphPairAtF H ext,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,hOm] <;> rfl
  · constructor
    · rintro ⟨tag,rows,hP,rfl,hO,hE⟩
      exact ⟨rows,hP,hO,hE⟩
    · rintro ⟨rows,hP,hO,hE⟩
      exact ⟨t three,rows,hP,rfl,hO,hE⟩

end DeltaFormula

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawActualGraphPairAtF
