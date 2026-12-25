import IUGregoryActualPhysicalUniversalWrap
import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryFiniteExpansionPairTheory
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawDescendingWrapEdges {D : Type u} (R : D→D→Prop) (top neg binder rows : D) : Prop :=
  ∀ low high child parent,R low top →
    (∀ z,R z high ↔ R z low ∨ z=low) →
    RawRunValue R rows high child → RawRunValue R rows low parent →
    RawAllOneWrap R neg binder child parent

def RawFiniteUniversalTrace {D : Type u} (R : D→D→Prop)
    (zero top bound neg binder input output rows : D) : Prop :=
  RawRunGraphOn R bound rows ∧ RawRunFunctional R rows ∧ RawDescendingWrapEdges R top neg binder rows ∧
    RawRunValue R rows top input ∧ RawRunValue R rows zero output

namespace DeltaFormula

def rawRunOtherValue {n : ℕ} (g x y : Fin n) : DeltaFormula n :=
  bExists g (fun a i => bindActualPair i (fun b u v =>
    (DeltaFormula.equal u ((b ∘ a) x)).and ((DeltaFormula.equal v ((b ∘ a) y)).neg)))

theorem realize_rawRunOtherValue {D : Type u} (R : D→D→Prop) {n : ℕ}
    (g x y : Fin n) (t : Fin n→D) :
    (rawRunOtherValue g x y).realize R t ↔ ∃ z, RawRunValue R (t g) (t x) z ∧ z≠t y := by
  simp only [rawRunOtherValue,realize_bExists]
  have e (i : D) :
      (bindActualPair (Fin.last n) fun b u v =>
        (DeltaFormula.equal u ((b ∘ Fin.castSucc) x)).and
          ((DeltaFormula.equal v ((b ∘ Fin.castSucc) y)).neg)).realize R (Fin.snoc t i) ↔
        ∃ a b, ModelsSetPair R i a b ∧ a=t x ∧ b≠t y := by
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun a b => a=t x ∧ b≠t y) ?_).trans ?_
    · intro s a r b
      simp [DeltaFormula.realize,Function.comp_apply]
    · rw [Fin.snoc_last]
  simp only [e,RawRunValue]
  aesop

def rawRunFunctionalF {n : ℕ} (g : Fin n) : DeltaFormula n :=
  (bExists g (fun a i => bindActualPair i (fun b x y =>
    rawRunOtherValue ((b ∘ a) g) x y))).neg

theorem realize_rawRunFunctionalF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (g : Fin n) (t : Fin n→D) :
    (rawRunFunctionalF g).realize R t ↔ RawRunFunctional R (t g) := by
  simp only [rawRunFunctionalF,DeltaFormula.realize,realize_bExists]
  have e (i : D) :
      (bindActualPair (Fin.last n) fun b x y =>
        rawRunOtherValue ((b ∘ Fin.castSucc) g) x y).realize R (Fin.snoc t i) ↔
        ∃ x y, ModelsSetPair R i x y ∧ ∃ z, RawRunValue R (t g) x z ∧ z≠y := by
    refine (realize_bindActualPair_of_exactRead R _ _ _
      (fun x y => ∃ z, RawRunValue R (t g) x z ∧ z≠y) ?_).trans ?_
    · intro s x r y
      simp [realize_rawRunOtherValue,Function.comp_apply]
    · rw [Fin.snoc_last]
  simp only [e]
  constructor
  · rintro h x y z ⟨i,hi,hp⟩ hz
    by_contra ney
    exact h ⟨i,hi,x,y,hp,z,hz,Ne.symm ney⟩
  · rintro h ⟨i,hi,x,y,hP,z,hz,hN⟩
    exact hN (h x z y hz ⟨i,hi,hP⟩)

def rawUniversalLowerRowF {n : ℕ} (top neg binder high child oneRow : Fin n) : DeltaFormula n :=
  bindActualPair oneRow (fun up low parent =>
    ((DeltaFormula.mem low (up top)).and (actualNumeralSuccessorF low (up high))).bImp
      (rawAllOneWrapF (up neg) (up binder) (up child) parent))

theorem realize_rawUniversalLowerRowF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (top neg binder high child oneRow : Fin n) (t : Fin n→D) :
    (rawUniversalLowerRowF top neg binder high child oneRow).realize R t ↔
      ∃ low parent,ModelsSetPair R (t oneRow) low parent ∧
        (R low (t top) ∧ (∀ z,R z (t high) ↔ R z low ∨ z=low) →
          RawAllOneWrap R (t neg) (t binder) (t child) parent) := by
  unfold rawUniversalLowerRowF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro ss low rr parent
  simp [DeltaFormula.realize,realize_bImp,realize_actualNumeralSuccessorF,realize_rawAllOneWrapF]

def rawUniversalUpperRowF {n : ℕ} (top neg binder rows oneRow : Fin n) : DeltaFormula n :=
  bindActualPair oneRow (fun up high child =>
    bAll (up rows) (fun lift row =>
      rawUniversalLowerRowF (lift (up top)) (lift (up neg)) (lift (up binder))
        (lift high) (lift child) row))

theorem realize_rawUniversalUpperRowF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (top neg binder rows oneRow : Fin n) (t : Fin n→D) :
    (rawUniversalUpperRowF top neg binder rows oneRow).realize R t ↔
      ∃ high child,ModelsSetPair R (t oneRow) high child ∧
        ∀ j,R j (t rows) → ∃ low parent,ModelsSetPair R j low parent ∧
          (R low (t top) ∧ (∀ z,R z high ↔ R z low ∨ z=low) →
            RawAllOneWrap R (t neg) (t binder) child parent) := by
  unfold rawUniversalUpperRowF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro ss high rr child
  simp only [realize_bAll,realize_rawUniversalLowerRowF,Fin.snoc_castSucc,Fin.snoc_last]

def rawUniversalEdgesF {n : ℕ} (top neg binder rows : Fin n) : DeltaFormula n :=
  bAll rows (fun up i=>rawUniversalUpperRowF (up top) (up neg) (up binder) (up rows) i)

theorem realize_rawUniversalEdgesF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (top neg binder rows : Fin n) (t : Fin n→D)
    (shape : ∀ i,R i (t rows)→∃ a b,ModelsSetPair R i a b) :
    (rawUniversalEdgesF top neg binder rows).realize R t ↔
      RawDescendingWrapEdges R (t top) (t neg) (t binder) (t rows) := by
  simp only [rawUniversalEdgesF,realize_bAll,realize_rawUniversalUpperRowF,Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro h low high child parent hLo hSucc ⟨i,hi,hHigh⟩ ⟨j,hj,hLow⟩
    obtain ⟨high',child',hHigh',keep⟩ := h i hi
    obtain ⟨rfl,rfl⟩ := hHigh.components_unique hHigh'
    obtain ⟨low',parent',hLow',good⟩ := keep j hj
    obtain ⟨rfl,rfl⟩ := hLow.components_unique hLow'
    exact good ⟨hLo,hSucc⟩
  · intro h i hi
    obtain ⟨high,child,hHigh⟩ := shape i hi
    refine ⟨high,child,hHigh,?_⟩
    intro j hj
    obtain ⟨low,parent,hLow⟩ := shape j hj
    exact ⟨low,parent,hLow,fun a=>h low high child parent a.1 a.2 ⟨i,hi,hHigh⟩ ⟨j,hj,hLow⟩⟩

def rawFiniteUniversalTraceF {n : ℕ} (zero top bound neg binder input output rows : Fin n) : DeltaFormula n :=
  (rawRunGraphOn bound rows).and
    ((rawRunFunctionalF rows).and
      ((rawUniversalEdgesF top neg binder rows).and
        ((rawRunValue rows top input).and (rawRunValue rows zero output))))

theorem realize_rawFiniteUniversalTraceF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (zero top bound neg binder input output rows : Fin n) (t : Fin n→D) :
    (rawFiniteUniversalTraceF zero top bound neg binder input output rows).realize R t ↔
      RawFiniteUniversalTrace R (t zero) (t top) (t bound) (t neg) (t binder) (t input) (t output) (t rows) := by
  simp only [rawFiniteUniversalTraceF,RawFiniteUniversalTrace,DeltaFormula.realize,
    realize_rawRunGraphOn,realize_rawRunFunctionalF,realize_rawRunValue]
  apply and_congr_right
  intro graph
  have shape (i : D) (hi : R i (t rows)) : ∃ a b,ModelsSetPair R i a b := by
    obtain ⟨a,b,_,hP⟩ := graph.1 i hi
    exact ⟨a,b,hP⟩
  rw [realize_rawUniversalEdgesF R top neg binder rows t shape]

end DeltaFormula

/-- For each given numeral width, one genuine finite set-coded
trace exists. The graph is indexed by current remaining arity, so
a descending edge consumes exactly one final argument slot. -/
theorem OmegaStandard.actual_finite_universal_trace
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (k neg binder input : ℕ) :
    ∃ output rows,RawFiniteUniversalTrace (rawMem E) (nums 0) (nums k) (nums (k+1))
      neg binder input output rows := by
  let R := rawMem E
  have empty (z : ℕ) : ¬R z (nums 0) := fun hz=>Bool.false_ne_true ((H.1 z).symm.trans hz)
  let next (z : ℕ) := Classical.choose (actual_allOne_wrap_exists pair neg binder z)
  let stage : ℕ→ℕ := Nat.rec input (fun _ a=>next a)
  have stageStep (s : ℕ) : RawAllOneWrap R neg binder (stage s) (stage (s+1)) :=
    Classical.choose_spec (actual_allOne_wrap_exists pair neg binder (stage s))
  let val (i : Fin (k+1)) := stage (k-i.val)
  obtain ⟨g,hg⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin (k+1)=>nums i) val
  have read (i : Fin (k+1)) : RawRunValue R g (nums i) (val i) := hg.1 i
  have key (x y : ℕ) (h : RawRunValue R g x y) :
      ∃ i : Fin (k+1),x=nums i ∧ y=val i := by
    obtain ⟨p,hp,hRead⟩ := h
    obtain ⟨i,hI⟩ := hg.2 p hp
    exact ⟨i,hRead.components_unique hI⟩
  have funRead : RawRunFunctional R g := by
    intro x y z hy hz
    obtain ⟨i,ei,ey⟩ := key x y hy
    obtain ⟨j,ej,ez⟩ := key x z hz
    have e : i=j := Fin.ext (H.nat_injective (ei.symm.trans ej))
    exact ey.trans ((congrArg val e).trans ez.symm)
  have over : RawRunGraphOn R (nums (k+1)) g := by
    constructor
    · intro p hp
      obtain ⟨i,hI⟩ := hg.2 p hp
      exact ⟨nums i,val i,H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩,hI⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hp
      exact ⟨val ⟨i,hi⟩,read ⟨i,hi⟩⟩
  have down : RawDescendingWrapEdges R (nums k) neg binder g := by
    intro low high child parent hLow hSucc hChild hParent
    obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hLow
    have highEq : high=nums (i+1) := ext _ _ (fun z=>(hSucc z).trans (H.2.1 i z).symm)
    subst high
    let here : Fin (k+1) := ⟨i,by omega⟩
    let before : Fin (k+1) := ⟨i+1,by omega⟩
    have cEq : child=val before := funRead _ _ _ hChild (read before)
    have pEq : parent=val here := funRead _ _ _ hParent (read here)
    have arithmetic : k-i=(k-(i+1))+1 := by omega
    rw [cEq,pEq]
    change RawAllOneWrap R neg binder (stage (k-(i+1))) (stage (k-i))
    rw [arithmetic]
    exact stageStep _
  refine ⟨stage k,g,over,funRead,down,?_ ,?_⟩
  · simpa [val,stage] using read ⟨k,by omega⟩
  · simpa [val] using read ⟨0,by omega⟩

/-- Read an arbitrary accepted finite trace as exactly the printed
universal closure of its actual input. The proof uses no semantic
equivalence justifying permutation of tuple slots: at every
inductive step .allOne consumes the literal last slot. -/
theorem ActualMarkedFormulaRead.read_finite_universal_trace
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary k output rows : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {p : Formula k} (input : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (trace : RawFiniteUniversalTrace (rawMem E) (nums 0) (nums k) (nums (k+1))
      (nums 1) (nums 2) input.root output rows) :
    ∃ O : ActualMarkedFormulaRead.{u} (E:=E) nums B p.universalClosure,O.root=output := by
  let R := rawMem E
  obtain ⟨over,unique,edges,hInput,hOutput⟩ := trace
  have visit (d : ℕ) (le : d≤k) (f : Formula d)
      (A : ActualMarkedFormulaRead.{u} (E:=E) nums B f) (hA : RawRunValue R rows (nums d) A.root) :
      ∃ O : ActualMarkedFormulaRead.{u} (E:=E) nums B f.universalClosure,O.root=output := by
    induction d with
    | zero => exact ⟨A,unique _ _ _ hA hOutput⟩
    | succ d ih =>
      have hLow : R (nums d) (nums k) := H.member_nat_iff.mpr ⟨d,by omega,rfl⟩
      obtain ⟨out,hOut⟩ := over.2 (nums d) (H.member_nat_iff.mpr ⟨d,by omega,rfl⟩)
      have step := edges (nums d) (nums (d+1)) A.root out hLow (H.2.1 d) hA hOut
      obtain ⟨P,hP⟩ := ActualMarkedFormulaRead.read_given_allOne H parser tags hn hb hnb A step
      exact ih (by omega) f.allOne P (hP.symm ▸ hOut)
  exact visit k (Nat.le_refl _) p input hInput

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawFiniteUniversalTraceF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_finite_universal_trace
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.read_finite_universal_trace
