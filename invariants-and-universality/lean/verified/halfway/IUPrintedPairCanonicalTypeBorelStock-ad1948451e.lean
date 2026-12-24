import IUPrintedTheorem451Stock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S
local notation "Pair" => Diagram D × Diagram D

theorem printedPair_vertexEq_measurable (hc : Countable (Rank a)) (r : Rank a) (i j : ℕ) :
    MeasurableSet {p : Pair | vertexEq D p.1 p.2 r i j} := by
  have h := (readsFullVertex L hc D r).borel (fsBorel L r.1)
  exact h.preimage ((measurable_fst.prodMk measurable_const).prodMk
    (measurable_snd.prodMk measurable_const))

private theorem pairMeas_forall {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (P : ι→X→Prop) (h : ∀ i,MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i,P i x} := by
  have E : {x | ∀ i,P i x} = ⋂ i,{x | P i x} := by ext x; simp
  rw [E]
  exact MeasurableSet.iInter h

private theorem pairMeas_exists {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (P : ι→X→Prop) (h : ∀ i,MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i,P i x} := by
  have E : {x | ∃ i,P i x} = ⋃ i,{x | P i x} := by ext x; simp
  rw [E]
  exact MeasurableSet.iUnion h

private theorem pairMeas_imp {X : Type*} [MeasurableSpace X] (P Q : X→Prop)
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x→Q x} := by
  have E : {x | P x→Q x} = {x | P x}ᶜ ∪ {x | Q x} := by ext x; exact imp_iff_not_or
  rw [E]
  exact hP.compl.union hQ

private theorem pairMeas_iff {X : Type*} [MeasurableSpace X] (P Q : X→Prop)
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x↔Q x} := by
  have E : {x | P x↔Q x} = {x | P x→Q x} ∩ {x | Q x→P x} := by
    ext x
    exact iff_iff_implies_and_implies
  rw [E]
  exact (pairMeas_imp P Q hP hQ).inter (pairMeas_imp Q P hQ hP)

theorem printedPairRawSuccessorTrace_measurable (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i j : ℕ) :
    MeasurableSet {p : Pair | PrintedRawSuccessorTrace D r s hs hLt pa e p.1 p.2 i j} := by
  let f (x : Diagram D) (i n : ℕ) := printedPairSuccessorRead S x r s hs hLt pa e i n
  have hPar : MeasurableSet {p : Pair | parentEq (fun t=>vertexEq D p.1 p.2 t.1) pa i j} := by
    cases pa with
    | none => exact MeasurableSet.univ
    | some k => exact printedPair_vertexEq_measurable S hc k.rank.1 (k.parent i) (k.parent j)
  have hCast {s t : Shape r} (h : s=t) : Measurable (Eq.mp (congrArg Shape.Entry h)) := by
    subst t
    exact measurable_id
  have hRead (i n : ℕ) : Measurable (fun x=>f x i n) :=
    (measurable_pi_apply n).comp ((hCast e).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply r)))
  have hOn (i l : ℕ) :
      MeasurableSet {x : Diagram D | ∃ n,f x i n=true ∧ vertexEq D x x s n l} := by
    apply pairMeas_exists
    intro n
    exact ((measurableSet_singleton true).preimage (hRead i n)).inter
      ((printedPair_vertexEq_measurable S hc s n l).preimage (measurable_id.prodMk measurable_id))
  have hNbr : MeasurableSet {p : Pair | ∀ l k : ℕ,vertexEq D p.1 p.2 s l k →
      ((∃ n,f p.1 i n=true ∧ vertexEq D p.1 p.1 s n l) ↔
        (∃ n,f p.2 j n=true ∧ vertexEq D p.2 p.2 s n k))} := by
    apply pairMeas_forall
    intro l
    apply pairMeas_forall
    intro k
    exact pairMeas_imp _ _ (printedPair_vertexEq_measurable S hc s l k)
      (pairMeas_iff _ _ ((hOn i l).preimage measurable_fst) ((hOn j k).preimage measurable_snd))
  exact hPar.inter hNbr

theorem printedPairOriginalNextCovers_measurable (hc : Countable (Rank a)) (s : Rank a) :
    MeasurableSet {p : Pair | PrintedPairOriginalNextCovers D s p.1 p.2} := by
  by_cases hs : s.1+1<a
  · let r : Rank a := ⟨s.1+1,hs⟩
    obtain ⟨par,hLt,e⟩ := shape_at_successor (show s.1+1=r.1 from rfl) ((printedDiagramSpec S).shape r)
    have E : {p : Pair | PrintedPairOriginalNextCovers D s p.1 p.2} =
        {p : Pair | ∀ i,∃ j,PrintedRawSuccessorTrace D r s rfl hLt par e p.1 p.2 i j} := by
      ext p
      exact printedPairOriginalNextCovers_iff_actual D s r rfl hLt par e p.1 p.2
    rw [E]
    exact pairMeas_forall _ (fun i=>pairMeas_exists _ (fun j=>
      printedPairRawSuccessorTrace_measurable S hc r s rfl hLt par e i j))
  · have E : {p : Pair | PrintedPairOriginalNextCovers D s p.1 p.2}=univ := by
      ext p
      exact ⟨fun _=>trivial,fun _ r h=>False.elim (hs (h ▸ r.2))⟩
    rw [E]
    exact MeasurableSet.univ

theorem printedPairOriginalType_fibres_measurable (hc : Countable (Rank a)) (s : Rank a)
    (t : PrintedPairColorType) : MeasurableSet {p : Pair | printedPairOriginalType D s p.1 p.2=t} := by
  let L (p : Pair) := ∀ i,∃ j,vertexEq D p.1 p.2 s i j
  let R (p : Pair) := ∀ i,∃ j,vertexEq D p.2 p.1 s i j
  let C (p : Pair) := PrintedPairOriginalNextCovers D s p.1 p.2
  let C' (p : Pair) := PrintedPairOriginalNextCovers D s p.2 p.1
  let I (p : Pair) := ¬L p∧¬R p
  let G (p : Pair) := (L p→C p)∧(R p→C' p)
  have hL : MeasurableSet {p | L p} := pairMeas_forall _ (fun i=>pairMeas_exists _ (fun j=>
    printedPair_vertexEq_measurable S hc s i j))
  have hR : MeasurableSet {p | R p} := hL.preimage (measurable_snd.prodMk measurable_fst)
  have hC : MeasurableSet {p | C p} := printedPairOriginalNextCovers_measurable S hc s
  have hC' : MeasurableSet {p | C' p} := hC.preimage (measurable_snd.prodMk measurable_fst)
  have hI : MeasurableSet {p | I p} := hL.compl.inter hR.compl
  have hG : MeasurableSet {p | G p} := (pairMeas_imp L C hL hC).inter (pairMeas_imp R C' hR hC')
  cases t with
  | incomparable =>
    convert hI using 1
    ext p
    change (if I p then PrintedPairColorType.incomparable else
      if G p then .good else .bad)=.incomparable ↔ I p
    by_cases hi : I p <;> by_cases hg : G p <;> simp [hi,hg]
  | good =>
    convert hI.compl.inter hG using 1
    ext p
    change (if I p then PrintedPairColorType.incomparable else if G p then .good else .bad)=.good ↔ ¬I p∧G p
    by_cases hi : I p <;> by_cases hg : G p <;> simp [hi,hg]
  | bad =>
    convert hI.compl.inter hG.compl using 1
    ext p
    change (if I p then PrintedPairColorType.incomparable else if G p then .good else .bad)=.bad ↔ ¬I p∧¬G p
    by_cases hi : I p <;> by_cases hg : G p <;> simp [hi,hg]


variable {S} in
theorem printedPair_vertexEquiv (hc : Countable (Rank a)) (r : Rank a) :
    Equivalence (VertexComparison D (id : Diagram D → Diagram D) r) :=
  (readsFullVertex L hc D r).equivalence

theorem printedPairVertex_trans (hc : Countable (Rank a)) (r : Rank a)
    {x y z : Diagram D} {i j k : ℕ}
    (h₁ : vertexEq D x y r i j) (h₂ : vertexEq D y z r j k) : vertexEq D x z r i k := by
  let H := printedPair_vertexEquiv (S:=S) hc r
  exact H.trans (x:=(x,i)) (y:=(y,j)) (z:=(z,k)) h₁ h₂

theorem printedPairVertex_symm (hc : Countable (Rank a)) (r : Rank a)
    {x y : Diagram D} {i j : ℕ} (h : vertexEq D x y r i j) : vertexEq D y x r j i := by
  let H := printedPair_vertexEquiv (S:=S) hc r
  exact H.symm (x:=(x,i)) (y:=(y,j)) h

private theorem pairSuccessor_vertexEq {r s : Rank a} {hs : s.1+1=r.1} {hlt : s.1<r.1}
    {p : Option (ParentSpec r)} (e : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (i j : ℕ) :
    vertexEq D x y r i j ↔
      neighborEq (vertexEq D x y s) (Eq.mp (congrArg Shape.Entry e) (x r i))
        (Eq.mp (congrArg Shape.Entry e) (y r j)) ∧ parentEq (fun t=>vertexEq D x y t.1) p i j := by
  have H (c : Shape r) (ec : c=.successor ⟨s,hlt⟩ hs p) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D x y t.1) f g i j ↔
      neighborEq (vertexEq D x y s) (Eq.mp (congrArg Shape.Entry ec) f)
        (Eq.mp (congrArg Shape.Entry ec) g) ∧ parentEq (fun t=>vertexEq D x y t.1) p i j := by
    subst c
    rfl
  exact (vertexEq_unfold D x y r i j).trans (H _ e _ _)

private theorem pairTrace_neighbor_congr (hc : Countable (Rank a)) (s : Rank a)
    {x x' : Diagram D} {f f' : ℕ→Bool} {l l' : ℕ}
    (hN : neighborEq (vertexEq D x x' s) f f') (hL : vertexEq D x x' s l l') :
    (∃ n,f n=true ∧ vertexEq D x x s n l) ↔ (∃ n,f' n=true ∧ vertexEq D x' x' s n l') := by
  constructor
  · rintro ⟨n,hn,hnl⟩
    obtain ⟨m,hm,hnm⟩ := hN.1 n hn
    exact ⟨m,hm,printedPairVertex_trans S hc s (printedPairVertex_symm S hc s hnm)
      (printedPairVertex_trans S hc s hnl hL)⟩
  · rintro ⟨m,hm,hml⟩
    obtain ⟨n,hn,hnm⟩ := hN.2 m hm
    exact ⟨n,hn,printedPairVertex_trans S hc s hnm
      (printedPairVertex_trans S hc s hml (printedPairVertex_symm S hc s hL))⟩

theorem printedPairRawSuccessorTrace_invariance (hc : Countable (Rank a))
    {r s : Rank a} {hs : s.1+1=r.1} {hlt : s.1<r.1}
    {p : Option (ParentSpec r)} (e : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    {x x' y y' : Diagram D} {i i' j j' : ℕ}
    (hXS : rosterEq D x x' s) (hYS : rosterEq D y y' s)
    (hX : vertexEq D x x' r i i') (hY : vertexEq D y y' r j j') :
    PrintedRawSuccessorTrace D r s hs hlt p e x y i j ↔
      PrintedRawSuccessorTrace D r s hs hlt p e x' y' i' j' := by
  have hx := (pairSuccessor_vertexEq S e x x' i i').mp hX
  have hy := (pairSuccessor_vertexEq S e y y' j j').mp hY
  have hP : parentEq (fun t=>vertexEq D x y t.1) p i j ↔
      parentEq (fun t=>vertexEq D x' y' t.1) p i' j' := by
    cases p with
    | none => rfl
    | some q =>
      unfold parentEq at *
      exact ⟨fun h=>printedPairVertex_trans S hc q.rank.1 (printedPairVertex_symm S hc q.rank.1 hx.2)
          (printedPairVertex_trans S hc q.rank.1 h hy.2),
        fun h=>printedPairVertex_trans S hc q.rank.1 hx.2
          (printedPairVertex_trans S hc q.rank.1 h (printedPairVertex_symm S hc q.rank.1 hy.2))⟩
  constructor
  · rintro ⟨hp,H⟩
    refine ⟨hP.mp hp,?_⟩
    intro l' k' he
    obtain ⟨l,hl⟩ := hXS.2 l'
    obtain ⟨k,hk⟩ := hYS.2 k'
    have he₀ := printedPairVertex_trans S hc s hl
      (printedPairVertex_trans S hc s he (printedPairVertex_symm S hc s hk))
    exact (pairTrace_neighbor_congr S hc s hx.1 hl).symm.trans
      ((H l k he₀).trans (pairTrace_neighbor_congr S hc s hy.1 hk))
  · rintro ⟨hp,H⟩
    refine ⟨hP.mpr hp,?_⟩
    intro l k he
    obtain ⟨l',hl⟩ := hXS.1 l
    obtain ⟨k',hk⟩ := hYS.1 k
    have he₀ := printedPairVertex_trans S hc s (printedPairVertex_symm S hc s hl)
      (printedPairVertex_trans S hc s he hk)
    exact (pairTrace_neighbor_congr S hc s hx.1 hl).trans
      ((H l' k' he₀).trans (pairTrace_neighbor_congr S hc s hy.1 hk).symm)

theorem printedPairOriginalNextCovers_invariance (hc : Countable (Rank a)) (s : Rank a)
    {x x' y y' : Diagram D} (hX : Prefix D a x x') (hY : Prefix D a y y') :
    PrintedPairOriginalNextCovers D s x y ↔ PrintedPairOriginalNextCovers D s x' y' := by
  constructor
  · intro H r hs hlt p e i'
    obtain ⟨i,hi⟩ := (hX r r.2).2 i'
    obtain ⟨j,hj⟩ := H r hs hlt p e i
    obtain ⟨j',hj'⟩ := (hY r r.2).1 j
    exact ⟨j',(printedPairRawSuccessorTrace_invariance S hc e (hX s s.2) (hY s s.2) hi hj').mp hj⟩
  · intro H r hs hlt p e i
    obtain ⟨i',hi⟩ := (hX r r.2).1 i
    obtain ⟨j',hj'⟩ := H r hs hlt p e i'
    obtain ⟨j,hj⟩ := (hY r r.2).2 j'
    exact ⟨j,(printedPairRawSuccessorTrace_invariance S hc e (hX s s.2) (hY s s.2) hi hj).mpr hj'⟩

theorem printedPair_rosterInclusion_invariance (hc : Countable (Rank a)) (s : Rank a)
    {x x' y y' : Diagram D} (hX : rosterEq D x x' s) (hY : rosterEq D y y' s) :
    (∀ i,∃ j,vertexEq D x y s i j) ↔ (∀ i,∃ j,vertexEq D x' y' s i j) := by
  constructor
  · intro H i'
    obtain ⟨i,hi⟩ := hX.2 i'
    obtain ⟨j,hj⟩ := H i
    obtain ⟨j',hj'⟩ := hY.1 j
    exact ⟨j',printedPairVertex_trans S hc s (printedPairVertex_symm S hc s hi)
      (printedPairVertex_trans S hc s hj hj')⟩
  · intro H i
    obtain ⟨i',hi⟩ := hX.1 i
    obtain ⟨j',hj'⟩ := H i'
    obtain ⟨j,hj⟩ := hY.2 j'
    exact ⟨j,printedPairVertex_trans S hc s hi (printedPairVertex_trans S hc s hj'
      (printedPairVertex_symm S hc s hj))⟩

theorem printedPairOriginalType_invariance (hc : Countable (Rank a)) (s : Rank a)
    {x x' y y' : Diagram D} (hX : Prefix D a x x') (hY : Prefix D a y y') :
    printedPairOriginalType D s x y = printedPairOriginalType D s x' y' := by
  unfold printedPairOriginalType
  simp only [printedPair_rosterInclusion_invariance S hc s (hX s s.2) (hY s s.2),
    printedPair_rosterInclusion_invariance S hc s (hY s s.2) (hX s s.2),
    printedPairOriginalNextCovers_invariance S hc s hX hY,
    printedPairOriginalNextCovers_invariance S hc s hY hX]

theorem printedPairOriginalType_symmetric (s : Rank a) (x y : Diagram D) :
    printedPairOriginalType D s x y = printedPairOriginalType D s y x := by
  unfold printedPairOriginalType
  simp only [and_comm]


/-- The literal type alphabet: there is no B symbol at a terminal rank. -/
def PrintedPairSymbols (a : Ordinal.{u}) :=
  {p : Rank a × PrintedPairColorType // p.2≠.bad ∨ p.1.1+1<a}

def printedPairKindIndex : PrintedPairColorType→Fin 3
  | .incomparable => 0
  | .good => 1
  | .bad => 2

theorem printedPairKindIndex_injective : Injective printedPairKindIndex := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

instance : Countable PrintedPairColorType := printedPairKindIndex_injective.countable
instance [Countable (Rank a)] : Countable (PrintedPairSymbols a) := by
  unfold PrintedPairSymbols
  infer_instance
instance : MeasurableSpace (PrintedPairSymbols a) := ⊤
instance : DiscreteMeasurableSpace (PrintedPairSymbols a) := ⟨fun _=>trivial⟩

theorem printedPairOriginalType_notBad_terminal (s : Rank a) (h : ¬s.1+1<a) (x y : Diagram D) :
    printedPairOriginalType D s x y≠.bad := by
  have next (x y : Diagram D) : PrintedPairOriginalNextCovers D s x y := by
    intro r hr
    exact False.elim (h (hr ▸ r.2))
  unfold printedPairOriginalType
  simp [next]
  split <;> decide

noncomputable def printedPairFirstDifference (p : PrintedInequivalentPair D) : Rank a :=
  Classical.choose (printedLeastFailedComparisonRank D a p.1.1 p.1.2 p.2)

theorem printedPairFirstDifference_spec (p : PrintedInequivalentPair D) :
    Prefix D (printedPairFirstDifference S p).1 p.1.1 p.1.2 ∧
      ¬rosterEq D p.1.1 p.1.2 (printedPairFirstDifference S p) :=
  (Classical.choose_spec (printedLeastFailedComparisonRank D a p.1.1 p.1.2 p.2)).2

theorem printedPairFirstDifference_eq_iff (p : PrintedInequivalentPair D) (r : Rank a) :
    printedPairFirstDifference S p=r ↔ Prefix D r.1 p.1.1 p.1.2 ∧ ¬rosterEq D p.1.1 p.1.2 r := by
  constructor
  · rintro rfl
    exact printedPairFirstDifference_spec S p
  · rintro ⟨hp,hr⟩
    obtain ⟨h,x⟩ := printedPairFirstDifference_spec S p
    rcases lt_trichotomy (printedPairFirstDifference S p).1 r.1 with h₀|h₀|h₀
    · exact (x (hp _ h₀)).elim
    · exact Subtype.ext h₀
    · exact (hr (h _ h₀)).elim

/-- First difference together with the original semantic inclusion/trace test. -/
noncomputable def printedPairSymbol (p : PrintedInequivalentPair D) : PrintedPairSymbols a :=
  let r := printedPairFirstDifference S p
  ⟨(r,printedPairOriginalType D r p.1.1 p.1.2),by
    by_cases h : r.1+1<a
    · exact Or.inr h
    · exact Or.inl (printedPairOriginalType_notBad_terminal S r h p.1.1 p.1.2)⟩

theorem printedPairSymbol_fibre (p : PrintedInequivalentPair D) (t : PrintedPairSymbols a) :
    printedPairSymbol S p=t ↔
    (Prefix D t.1.1.1 p.1.1 p.1.2 ∧ ¬rosterEq D p.1.1 p.1.2 t.1.1) ∧
    printedPairOriginalType D t.1.1 p.1.1 p.1.2=t.1.2 := by
  constructor
  · intro h
    have e := congrArg (fun v : PrintedPairSymbols a=>v.1.1) h
    have c := congrArg (fun v : PrintedPairSymbols a=>v.1.2) h
    change printedPairFirstDifference S p=t.1.1 at e
    change printedPairOriginalType D (printedPairFirstDifference S p) p.1.1 p.1.2=t.1.2 at c
    exact ⟨(printedPairFirstDifference_eq_iff S p _).mp e,e ▸ c⟩
  · rintro ⟨h,c⟩
    have e := (printedPairFirstDifference_eq_iff S p _).mpr h
    apply Subtype.ext
    refine Prod.ext e ?_
    change printedPairOriginalType D (printedPairFirstDifference S p) p.1.1 p.1.2=t.1.2
    rwa [e]

theorem printedPairSymbol_measurable (hc : Countable (Rank a)) : Measurable (printedPairSymbol S) := by
  let _ : Countable (Rank a) := hc
  have h (t : PrintedPairSymbols a) :
      MeasurableSet {p : PrintedInequivalentPair D | printedPairSymbol S p=t} := by
    have E : {p : PrintedInequivalentPair D | printedPairSymbol S p=t} =
      Subtype.val ⁻¹' {p : Pair | (Prefix D t.1.1.1 p.1 p.2 ∧ ¬rosterEq D p.1 p.2 t.1.1) ∧
        printedPairOriginalType D t.1.1 p.1 p.2=t.1.2} := by
      ext p
      exact printedPairSymbol_fibre S p t
    rw [E]
    exact (((prefixBorel L hc D t.1.1.1).inter
      ((readsFullRoster L hc D t.1.1).borel (fsBorel L _)).compl).inter
      (printedPairOriginalType_fibres_measurable S hc t.1.1 t.1.2)).preimage measurable_subtype_coe
  intro A _
  have E : printedPairSymbol S ⁻¹' A = ⋃ t : A,{p | printedPairSymbol S p=t.1} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq,Subtype.exists]
    exact ⟨fun hx=>⟨_,hx,rfl⟩,fun ⟨t,ht,e⟩=>e.symm ▸ ht⟩
  rw [E]
  exact MeasurableSet.iUnion (fun t=>h t.1)

theorem printedPairSymbol_invariance (hc : Countable (Rank a))
    (p q : PrintedInequivalentPair D) (hX : Prefix D a p.1.1 q.1.1)
    (hY : Prefix D a p.1.2 q.1.2) : printedPairSymbol S p=printedPairSymbol S q := by
  symm
  apply (printedPairSymbol_fibre S q (printedPairSymbol S p)).mpr
  let r := printedPairFirstDifference S p
  obtain ⟨pr,rr⟩ := printedPairFirstDifference_spec S p
  change (Prefix D r.1 q.1.1 q.1.2 ∧ ¬rosterEq D q.1.1 q.1.2 r) ∧
    printedPairOriginalType D r q.1.1 q.1.2=printedPairOriginalType D r p.1.1 p.1.2
  let hR (s : Rank a) := (readsFullRoster L hc D s).equivalence
  refine ⟨⟨fun s hs=>(hR s).trans ((hR s).symm (hX s s.2)) ((hR s).trans (pr s hs) (hY s s.2)),
    fun e=>rr ((hR r).trans (hX r r.2) ((hR r).trans e ((hR r).symm (hY r r.2))))⟩,
    (printedPairOriginalType_invariance S hc r hX hY).symm⟩

theorem printedPairSymbol_symm (hc : Countable (Rank a))
    (p q : PrintedInequivalentPair D) (hX : p.1.1=q.1.2) (hY : p.1.2=q.1.1) :
    printedPairSymbol S p=printedPairSymbol S q := by
  symm
  apply (printedPairSymbol_fibre S q (printedPairSymbol S p)).mpr
  let r := printedPairFirstDifference S p
  obtain ⟨pr,rr⟩ := printedPairFirstDifference_spec S p
  change (Prefix D r.1 q.1.1 q.1.2 ∧ ¬rosterEq D q.1.1 q.1.2 r) ∧
    printedPairOriginalType D r q.1.1 q.1.2=printedPairOriginalType D r p.1.1 p.1.2
  rw [←hX,←hY]
  exact ⟨⟨(prefixEquivalence L hc D r.1).symm pr,
    fun e=>rr ((readsFullRoster L hc D r).equivalence.symm e)⟩,
    printedPairOriginalType_symmetric S r _ _⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairSymbol_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairSymbol_invariance
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairSymbol_symm
