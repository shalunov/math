import IU4102CodeEmptyRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TagTuple (p i x y : V) : Prop := ∃ q, pair q x y ∧ pair p i q
def tagTupleF (p i x y : Nat) : F :=
  ex (both (pairF 0 (x+1) (y+1)) (pairF (p+1) (i+1) 0))
theorem tagTupleS (s : Nat → V) (p i x y : Nat) :
    sat (tagTupleF p i x y) s ↔ TagTuple (s p) (s i) (s x) (s y) := by
  simp only [tagTupleF,TagTuple,exS,andS,pairS,push]

theorem tupleInj {p i x y j u v : V} (h : TagTuple p i x y) (k : TagTuple p j u v) :
    i = j ∧ x = u ∧ y = v := by
  obtain ⟨r,rx,pr⟩ := h
  obtain ⟨s,su,ps⟩ := k
  obtain ⟨e,rfl⟩ := pairInj pr ps
  exact ⟨e,pairInj rx su⟩

theorem tupleExists (H : ZF V) (i x y : V) : ∃ p, TagTuple p i x y := by
  obtain ⟨q,hq⟩ := pairExists H x y
  obtain ⟨p,hp⟩ := pairExists H i q
  exact ⟨p,q,hq,hp⟩

theorem tupleEq (H : ZF V) {p q i x y : V} (h : TagTuple p i x y) (k : TagTuple q i x y) :
    p = q := by
  obtain ⟨r,rx,pr⟩ := h
  obtain ⟨s,sx,qs⟩ := k
  have e := pairEq H rx sx
  subst s
  exact pairEq H pr qs

def TagRecord (A C p : V) : Prop :=
  ∃ i x y, i ∈ A ∧ row C i x ∧ row C i y ∧ TagTuple p i x y
def tagRecordF (A C p : Nat) : F :=
  ex <| ex <| ex <| both (.mem 2 (A+3)) <|
  both (rowF (C+3) 2 1) <| both (rowF (C+3) 2 0) (tagTupleF (p+3) 2 1 0)
theorem tagRecordS (s : Nat → V) (A C p : Nat) :
    sat (tagRecordF A C p) s ↔ TagRecord (s A) (s C) (s p) := by
  simp only [tagRecordF,TagRecord,exS,andS,sat,rowS,tagTupleS,push]

theorem tagRecords (H : ZF V) (A C : V) :
    ∃ U : V, ∀ p : V, p ∈ U ↔ TagRecord A C p := by
  obtain ⟨R,hR⟩ := rangeSetExists H C
  obtain ⟨B,hB⟩ := H.2.2.2.2.1 R
  have allC (i x : V) (ix : row C i x) : x ∈ B := by
    obtain ⟨D,iD,xD⟩ := ix
    exact (hB x).mpr ⟨D,(((hR R).mpr rfl) D).mpr ⟨i,iD⟩,xD⟩
  obtain ⟨D,hD⟩ := pairBound H B B
  obtain ⟨S,hS⟩ := pairBound H A D
  obtain ⟨U,hU⟩ := sep H S (TagRecord A C) (tagRecordF 1 2 0)
    (push A fun _ => C) (by intro; simp only [tagRecordS,push])
  refine ⟨U,fun p => (hU p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,x,y,ia,hx,hy,q,qxy,piq⟩
  exact hS i q p ia (hD x y q (allC i x hx) (allC i y hy) qxy) piq

def BoundedTag (U T i x y : V) : Prop := ∃ p, p ∈ U ∧ p ∈ T ∧ TagTuple p i x y
def boundedTagF (U T i x y : Nat) : F :=
  ex <| both (.mem 0 (U+1)) <| both (.mem 0 (T+1)) (tagTupleF 0 (i+1) (x+1) (y+1))
theorem boundedTagS (s : Nat → V) (U T i x y : Nat) :
    sat (boundedTagF U T i x y) s ↔ BoundedTag (s U) (s T) (s i) (s x) (s y) := by
  simp only [boundedTagF,BoundedTag,exS,andS,sat,tagTupleS,push]

/-- The tag evaluator works on actual elements of a stage C_i. At successors
and limits it evaluates only the corresponding strictly earlier entries. -/
def TagEquation (U T L b i x y : V) : Prop :=
  (void i ∧ val b x y) ∨
    (∃ j, succ j i ∧ ∀ n v u, val x n v → val y n u → BoundedTag U T j v u) ∨
    (lim i ∧ ∀ n j v u, rel L i n j → val x n v → val y n u → BoundedTag U T j v u)

def tagEquationF (U T L b i x y : Nat) : F :=
  alt (both (voidF i) (valF b x y)) <| alt
    (ex (both (succF 0 (i+1)) (.all (.all (.all
      (.imp (valF (x+4) 2 1) (.imp (valF (y+4) 2 0)
        (boundedTagF (U+4) (T+4) 3 1 0))))))))
    (both (limF i) (.all (.all (.all (.all (.imp (relF (L+4) (i+4) 3 2)
      (.imp (valF (x+4) 3 1) (.imp (valF (y+4) 3 0)
        (boundedTagF (U+4) (T+4) 2 1 0)))))))))

theorem tagEquationS (s : Nat → V) (U T L b i x y : Nat) :
    sat (tagEquationF U T L b i x y) s ↔ TagEquation (s U) (s T) (s L) (s b) (s i) (s x) (s y) := by
  simp only [tagEquationF,TagEquation,orS,andS,voidS,valS,exS,succS,sat,boundedTagS,limS,relS,push]

def tagEquationProgram : F :=
  ex <| ex <| ex <| both (tagTupleF 3 2 1 0) (tagEquationF 5 4 6 7 2 1 0)

theorem tagEquationProgramS (U T L b p : V) :
    stepAt tagEquationProgram (push U (push L fun _ => b)) T p ↔
      ∃ i x y, TagTuple p i x y ∧ TagEquation U T L b i x y := by
  simp only [stepAt,tagEquationProgram,exS,andS,tagTupleS,tagEquationS,push]

theorem tagEquationCongr {w a L U T W b i x y : V} (lad : ladder w a L)
    (h : ∀ j, j ∈ i → ∀ r s, BoundedTag U T j r s ↔ BoundedTag U W j r s) :
    TagEquation U T L b i x y ↔ TagEquation U W L b i x y := by
  constructor
  · rintro (e|⟨j,s,k⟩|⟨e,k⟩)
    · exact .inl e
    · exact .inr (.inl ⟨j,s,fun n r t rx ty => (h j ((s j).mpr (.inr rfl)) r t).mp (k n r t rx ty)⟩)
    · exact .inr (.inr ⟨e,fun n j r s l rx sy =>
        (h j (ladderRankBelow lad l) r s).mp (k n j r s l rx sy)⟩)
  · rintro (e|⟨j,s,k⟩|⟨e,k⟩)
    · exact .inl e
    · exact .inr (.inl ⟨j,s,fun n r t rx ty => (h j ((s j).mpr (.inr rfl)) r t).mpr (k n r t rx ty)⟩)
    · exact .inr (.inr ⟨e,fun n j r s l rx sy =>
        (h j (ladderRankBelow lad l) r s).mpr (k n j r s l rx sy)⟩)

structure TagTable (a C L b U T : V) : Prop where
  types : ∀ i x y, BoundedTag U T i x y → le i a ∧ row C i x ∧ row C i y
  eq : ∀ i x y, le i a → row C i x → row C i y →
    (BoundedTag U T i x y ↔ TagEquation U T L b i x y)

/-- One actual bounded, causal table in the model, for all ranks at once.
No geometry or Borel canonizer is part of the theorem input. -/
theorem buildTagTable (H : ZF V) {w a L C b : V} (ha : ord a) (lad : ladder w a L) :
    ∃ U T, TagTable a C L b U T := by
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨U,hU⟩ := tagRecords H A C
  have causal' : causal tagEquationProgram (push U (push L fun _ => b)) U A := by
    intro i _ p pu gi T W prev
    obtain ⟨j,x,y,_,_,_,pt⟩ := (hU p).mp pu
    obtain ⟨r,pr⟩ := gi
    obtain ⟨q,_,pq⟩ := pt
    have eq := (pairInj pr pq).1
    subst j
    have fixed (B : V) : stepAt tagEquationProgram (push U (push L fun _ => b)) B p ↔
        TagEquation U B L b i x y := by
      refine (tagEquationProgramS U B L b p).trans ⟨?_,?_⟩
      · rintro ⟨j,u,v,k,e⟩
        obtain ⟨rfl,rfl,rfl⟩ := tupleInj k ⟨q,‹pair q x y›,pq⟩
        exact e
      · exact fun h => ⟨i,x,y,⟨q,‹pair q x y›,pq⟩,h⟩
    refine (fixed T).trans ((tagEquationCongr lad ?_).trans (fixed W).symm)
    intro j ji x y
    constructor
    · rintro ⟨p',u,t,h⟩
      obtain ⟨r,rx,pr⟩ := h
      exact ⟨p',u,(prev j ji p' u ⟨r,pr⟩).mp t,r,rx,pr⟩
    · rintro ⟨p',u,t,h⟩
      obtain ⟨r,rx,pr⟩ := h
      exact ⟨p',u,(prev j ji p' u ⟨r,pr⟩).mpr t,r,rx,pr⟩
  obtain ⟨T,_,ht⟩ := stageRecursion H (succOrd ha hA) causal'
  refine ⟨U,T,⟨?_,?_⟩⟩
  · rintro i x y ⟨p,u,_,k⟩
    obtain ⟨j,v,z,jA,cv,cz,l⟩ := (hU p).mp u
    obtain ⟨rfl,rfl,rfl⟩ := tupleInj k l
    exact ⟨(hA i).mp jA,cv,cz⟩
  · intro i x y ia hx hy
    obtain ⟨p,hp⟩ := tupleExists H i x y
    have u := (hU p).mpr ⟨i,x,y,(hA i).mpr ia,hx,hy,hp⟩
    have g : grade p i := by obtain ⟨q,_,pq⟩ := hp; exact ⟨q,pq⟩
    have mem : p ∈ T ↔ TagEquation U T L b i x y := by
      refine (ht i ((hA i).mpr ia) p u g).trans
        ((tagEquationProgramS U T L b p).trans ⟨?_,?_⟩)
      · rintro ⟨j,v,z,k,e⟩
        obtain ⟨rfl,rfl,rfl⟩ := tupleInj hp k
        exact e
      · exact fun h => ⟨i,x,y,hp,h⟩
    exact ⟨fun ⟨q,_,t,k⟩ => mem.mp ((tupleEq H k hp) ▸ t),
      fun e => ⟨p,u,mem.mpr e,hp⟩⟩

end IU4102.Native
