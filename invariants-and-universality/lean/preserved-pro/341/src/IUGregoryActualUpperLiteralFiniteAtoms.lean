import IUGregoryActualFiniteNumeralIteration
import IUGregoryActualFreshMappedAtom

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

def RawLiteralFiniteGraph {D : Type u} (R : D→D→Prop) (entries : List (D×D)) (graph : D) : Prop :=
  (∀ p,R p graph→∃ e∈entries,ModelsSetPair R p e.1 e.2) ∧
  ∀ e∈entries,RawRunValue R graph e.1 e.2

namespace DeltaFormula

def anyLiteralPairF {n : ℕ} (row : Fin n) : List (Fin n×Fin n)→DeltaFormula n
  | [] => (DeltaFormula.equal row row).neg
  | (x,y)::rest => (actualPair row x y).bOr (anyLiteralPairF row rest)

theorem realize_anyLiteralPairF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (row : Fin n) (entries : List (Fin n×Fin n)) (t : Fin n→D) :
    (anyLiteralPairF row entries).realize R t ↔
      ∃ e∈entries,ModelsSetPair R (t row) (t e.1) (t e.2) := by
  induction entries with
  | nil => simp [anyLiteralPairF,DeltaFormula.realize]
  | cons e rest ih =>
    obtain ⟨x,y⟩ := e
    simp only [anyLiteralPairF,realize_bOr,realize_actualPair,ih,List.mem_cons]
    constructor
    · rintro (h|⟨e,he,hP⟩)
      · exact ⟨(x,y),Or.inl rfl,h⟩
      · exact ⟨e,Or.inr he,hP⟩
    · rintro ⟨e,rfl|he,hP⟩
      · exact Or.inl hP
      · exact Or.inr ⟨e,he,hP⟩

def allLiteralRowsF {n : ℕ} (graph : Fin n) : List (Fin n×Fin n)→DeltaFormula n
  | [] => .equal graph graph
  | (x,y)::rest => (rawRunValue graph x y).and (allLiteralRowsF graph rest)

theorem realize_allLiteralRowsF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (graph : Fin n) (entries : List (Fin n×Fin n)) (t : Fin n→D) :
    (allLiteralRowsF graph entries).realize R t ↔
      ∀ e∈entries,RawRunValue R (t graph) (t e.1) (t e.2) := by
  induction entries with
  | nil => simp [allLiteralRowsF,DeltaFormula.realize]
  | cons e rest ih =>
    obtain ⟨x,y⟩ := e
    simp only [allLiteralRowsF,DeltaFormula.realize,realize_rawRunValue,ih,List.mem_cons]
    constructor
    · rintro ⟨h,others⟩ e (rfl|he)
      · exact h
      · exact others e he
    · intro h
      exact ⟨h (x,y) (Or.inl rfl),fun e he=>h e (Or.inr he)⟩

def rawLiteralFiniteGraphF {n : ℕ} (graph : Fin n) (entries : List (Fin n×Fin n)) : DeltaFormula n :=
  (bAll graph (fun a row=>anyLiteralPairF row (entries.map (fun e=>(a e.1,a e.2))))).and
    (allLiteralRowsF graph entries)

theorem realize_rawLiteralFiniteGraphF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (graph : Fin n) (entries : List (Fin n×Fin n)) (t : Fin n→D) :
    (rawLiteralFiniteGraphF graph entries).realize R t ↔
      RawLiteralFiniteGraph R (entries.map (fun e=>(t e.1,t e.2))) (t graph) := by
  simp only [rawLiteralFiniteGraphF,RawLiteralFiniteGraph,DeltaFormula.realize,realize_bAll,
    realize_anyLiteralPairF,realize_allLiteralRowsF,Fin.snoc_last,List.mem_map]
  constructor
  · rintro ⟨only,each⟩
    constructor
    · intro row hr
      obtain ⟨v,⟨e,he,rfl⟩,hP⟩ := only row hr
      exact ⟨(t e.1,t e.2),⟨e,he,rfl⟩,by simpa only [Fin.snoc_castSucc] using hP⟩
    · rintro v ⟨e,he,rfl⟩
      exact each e he
  · rintro ⟨only,each⟩
    constructor
    · intro row hr
      obtain ⟨v,⟨e,he,rfl⟩,hP⟩ := only row hr
      exact ⟨(e.1.castSucc,e.2.castSucc),⟨e,he,rfl⟩,by simpa only [Fin.snoc_castSucc] using hP⟩
    · intro e he
      exact each (t e.1,t e.2) ⟨e,he,rfl⟩

def rawLiteralFiniteAtomF {n : ℕ} (atom root sym arity : Fin n)
    (entries : List (Fin n×Fin n)) : DeltaFormula n :=
  bindRawAtomFrame root (fun up tag label dom graph=>
    (((DeltaFormula.equal tag (up atom)).and (.equal label (up sym))).and (.equal dom (up arity))).and
      (rawLiteralFiniteGraphF graph (entries.map (fun e=>(up e.1,up e.2)))))

theorem realize_rawLiteralFiniteAtomF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (atom root sym arity : Fin n) (entries : List (Fin n×Fin n)) (t : Fin n→D) :
    (rawLiteralFiniteAtomF atom root sym arity entries).realize R t ↔
      ∃ g,RawAtomFrame R (t root) (t atom) (t sym) (t arity) g ∧
        RawLiteralFiniteGraph R (entries.map (fun e=>(t e.1,t e.2))) g := by
  unfold rawLiteralFiniteAtomF bindRawAtomFrame RawAtomFrame
  let good (args : D) := RawLiteralFiniteGraph R (entries.map (fun e=>(t e.1,t e.2))) args
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag front=>
    ∃ sym' mid arity' args,ModelsSetPair R front sym' mid ∧ ModelsSetPair R mid arity' args ∧
      ((tag=t atom ∧ sym'=t sym) ∧ arity'=t arity) ∧ good args) ?_).trans ?_
  · intro ss tag rr front
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun sym' mid=>
      ∃ arity' args,ModelsSetPair R mid arity' args ∧
        ((tag=t atom ∧ sym'=t sym) ∧ arity'=t arity) ∧ good args) ?_).trans ?_
    · intro ss' sym' rr' mid
      refine (realize_bindActualPair_of_exactRead R _ _ _ (fun arity' args=>
        ((tag=t atom ∧ sym'=t sym) ∧ arity'=t arity) ∧ good args) ?_).trans ?_
      · intro ss'' arity' rr'' args
        simp only [good,DeltaFormula.realize,realize_rawLiteralFiniteGraphF,Function.comp_apply,
          Fin.snoc_castSucc,Fin.snoc_last,List.map_map,Function.comp_def]
      · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_last]
      constructor
      · rintro ⟨l,m,hM,k,g,hG,ok,val⟩
        exact ⟨l,m,k,g,hM,hG,ok,val⟩
      · rintro ⟨l,m,k,g,hM,hG,ok,val⟩
        exact ⟨l,m,hM,k,g,hG,ok,val⟩
  · constructor
    · rintro ⟨tag,fr,hP,l,m,k,g,hM,hG,⟨⟨rfl,rfl⟩,rfl⟩,hVal⟩
      exact ⟨g,⟨fr,m,hP,hM,hG⟩,hVal⟩
    · rintro ⟨g,⟨fr,m,hP,hM,hG⟩,hVal⟩
      exact ⟨t atom,fr,hP,t sym,m,t arity,g,hM,hG,⟨⟨rfl,rfl⟩,rfl⟩,hVal⟩

end DeltaFormula

theorem rawLiteralFiniteGraph_iff_index_graph {D : Type u} {R : D→D→Prop}
    {n : ℕ} {idx val : Fin n→D} {graph : D} :
    RawLiteralFiniteGraph R (List.ofFn (fun i=>(idx i,val i))) graph ↔
      ModelsIndexGraph R idx val graph := by
  constructor
  · intro h
    constructor
    · intro i
      exact h.2 (idx i,val i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro row hr
      obtain ⟨e,he,hPair⟩ := h.1 row hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact ⟨i,hPair⟩
  · intro h
    constructor
    · intro row hr
      obtain ⟨i,hPair⟩ := h.2 row hr
      exact ⟨(idx i,val i),List.mem_ofFn.mpr ⟨i,rfl⟩,hPair⟩
    · rintro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact h.1 i

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawLiteralFiniteAtomF
#print axioms InvariantsUniversality.GregoryFragment.rawLiteralFiniteGraph_iff_index_graph
