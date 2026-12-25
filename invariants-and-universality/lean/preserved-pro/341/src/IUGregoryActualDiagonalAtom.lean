import IUGregoryActualFiniteUniversalTrace

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawDiagonalGraph {D : Type u} (R : D→D→Prop) (width graph : D) : Prop :=
  RawRunGraphOn R width graph ∧ ∀ row,R row graph→∃ i,ModelsSetPair R row i i

def RawDiagonalAtom {D : Type u} (R : D→D→Prop) (atom sym width p : D) : Prop :=
  ∃ graph,RawAtomFrame R p atom sym width graph ∧ RawDiagonalGraph R width graph

namespace DeltaFormula

def rawDiagonalGraphF {n : ℕ} (width graph : Fin n) : DeltaFormula n :=
  (rawRunGraphOn width graph).and
    (bAll graph (fun _ row=>bindActualPair row (fun _ a b=>.equal a b)))

theorem realize_rawDiagonalGraphF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (width graph : Fin n) (t : Fin n→D) :
    (rawDiagonalGraphF width graph).realize R t ↔ RawDiagonalGraph R (t width) (t graph) := by
  simp only [rawDiagonalGraphF,RawDiagonalGraph,DeltaFormula.realize,realize_rawRunGraphOn,realize_bAll]
  refine and_congr_right' ?_
  apply forall_congr'
  intro row
  refine imp_congr_right ?_
  intro _
  refine (realize_bindActualPair_of_exactRead R (Fin.last n) _ (Fin.snoc t row) (fun a b=>a=b) ?_).trans ?_
  · intro ss a rr b
    simp [DeltaFormula.realize]
  · rw [Fin.snoc_last]
    constructor
    · rintro ⟨a,b,hPair,rfl⟩
      exact ⟨a,hPair⟩
    · rintro ⟨a,hPair⟩
      exact ⟨a,a,hPair,rfl⟩

/-- The exact ordered diagonal argument graph of an arity axiom;
every input below the actual numeral width is present and
every raw graph member has the same input and output numeral. -/
def rawDiagonalAtomF {n : ℕ} (atom sym width p : Fin n) : DeltaFormula n :=
  bindAtomFrontF atom p
    (((DeltaFormula.equal (Fin.last n).castSucc sym.castSucc.castSucc)).and
      (bindPairSnocF (Fin.last (n+1))
        ((DeltaFormula.equal (Fin.last (n+2)).castSucc width.castSucc.castSucc.castSucc.castSucc).and
          (rawDiagonalGraphF (Fin.last (n+2)).castSucc (Fin.last (n+3))))))

theorem realize_rawDiagonalAtomF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (atom sym width p : Fin n) (t : Fin n→D) :
    (rawDiagonalAtomF atom sym width p).realize R t ↔
      RawDiagonalAtom R (t atom) (t sym) (t width) (t p) := by
  simp only [rawDiagonalAtomF,realize_bindAtomFrontF,DeltaFormula.realize,realize_bindPairSnocF,
    realize_rawDiagonalGraphF,Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨front,label,data,hTop,hLabel,rfl,dom,graph,hP,rfl,hGraph⟩
    exact ⟨graph,⟨front,data,hTop,hLabel,hP⟩,hGraph⟩
  · rintro ⟨graph,⟨front,data,hTop,hLabel,hP⟩,hGraph⟩
    exact ⟨front,t sym,data,hTop,hLabel,rfl,t width,graph,hP,rfl,hGraph⟩

def rawNegDiagonalAtomF {n : ℕ} (atom neg sym width p : Fin n) : DeltaFormula n :=
  bindActualPair p (fun up tag body =>
    (DeltaFormula.equal tag (up neg)).and (rawDiagonalAtomF (up atom) (up sym) (up width) body))

theorem realize_rawNegDiagonalAtomF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (atom neg sym width p : Fin n) (t : Fin n→D) :
    (rawNegDiagonalAtomF atom neg sym width p).realize R t ↔
      ∃ body,ModelsSetPair R (t p) (t neg) body ∧ RawDiagonalAtom R (t atom) (t sym) (t width) body := by
  unfold rawNegDiagonalAtomF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag body=>
    tag=t neg ∧ RawDiagonalAtom R (t atom) (t sym) (t width) body) ?_).trans ?_
  · intro ss tag rr body
    simp [DeltaFormula.realize,realize_rawDiagonalAtomF]
  · constructor
    · rintro ⟨tag,body,hP,rfl,hB⟩
      exact ⟨body,hP,hB⟩
    · rintro ⟨body,hP,hB⟩
      exact ⟨t neg,body,hP,rfl,hB⟩

end DeltaFormula

theorem OmegaStandard.rawDiagonalAtom_typed
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega k atom sym p : ℕ}
    (H : OmegaStandard E nums omega)
    (h : RawDiagonalAtom (rawMem E) atom sym (nums k) p) :
    TypedRawAtomTape (E:=E) nums p atom sym (id : Fin k→Fin k) := by
  obtain ⟨graph,frame,over,diag⟩ := h
  refine ⟨graph,frame,?_ ,?_⟩
  · intro i
    obtain ⟨val,row,hMem,hPair⟩ := over.2 (nums i) (H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩)
    obtain ⟨idx,hD⟩ := diag row hMem
    have e : val=nums i := (hPair.components_unique hD).2.trans
      (hPair.components_unique hD).1.symm
    exact ⟨row,hMem,by rw [e] at hPair; exact hPair⟩
  · intro row hr
    obtain ⟨i,val,hi,hPair⟩ := over.1 row hr
    obtain ⟨idx,hD⟩ := diag row hr
    obtain ⟨j,hj,rfl⟩ := H.member_nat_iff.mp hi
    have e : val=nums j := (hPair.components_unique hD).2.trans
      (hPair.components_unique hD).1.symm
    exact ⟨⟨j,hj⟩,by rw [e] at hPair; exact hPair⟩

theorem OmegaStandard.typed_id_atom_rawDiagonal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega k atom sym p : ℕ}
    (H : OmegaStandard E nums omega)
    (h : TypedRawAtomTape (E:=E) nums p atom sym (id : Fin k→Fin k)) :
    RawDiagonalAtom (rawMem E) atom sym (nums k) p := by
  obtain ⟨graph,frame,points,only⟩ := h
  refine ⟨graph,frame,⟨?_,?_⟩,?_⟩
  · intro row hr
    obtain ⟨i,hP⟩ := only row hr
    exact ⟨nums i,nums i,H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩,hP⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hx
    exact ⟨nums i,points ⟨i,hi⟩⟩
  · intro row hr
    obtain ⟨i,hP⟩ := only row hr
    exact ⟨nums i,hP⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawDiagonalAtomF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.rawDiagonalAtom_typed
