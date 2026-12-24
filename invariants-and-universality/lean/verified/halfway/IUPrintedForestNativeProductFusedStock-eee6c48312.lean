import IUPrintedForestGenericCutStock
import IUPrintedJointParameterizedPrefixCopyDedupStock
import Mathlib.Data.Nat.Pairing
import IUPrintedSingleMatchingDedupStock
import IUPrintedPairedCorpusMatchingStock
import Mathlib.Topology.Homeomorph.Lemmas
universe u v w

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

abbrev RecordSlot := Σ m : M, Rank (F.height m)×ℕ
abbrev RecordFibre (p : F.RecordSlot) := ((F.diagram p.1).shape p.2.1).Entry
abbrev BottomSlot (_F : PrintedForestDiagramSpec.{u,v} M) := M×ℕ

def bottom (m : M) : Rank (F.height m) := ⟨0,F.positive m⟩

def bottomToSlot : F.BottomSlot ↪ F.RecordSlot :=
  ⟨fun p=>⟨p.1,F.bottom p.1,p.2⟩,by
    rintro ⟨m,i⟩ ⟨k,j⟩ h
    have equal : m=k := congrArg Sigma.fst h
    subst k
    have e : (F.bottom m,i)=(F.bottom m,j) := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Prod.mk m) (congrArg Prod.snd e)⟩

def recordSpace : F.Space ≃ₜ (∀ p : F.RecordSlot,F.RecordFibre p) where
  toFun x p := x p.1 p.2.1 p.2.2
  invFun x p r j := x ⟨p,r,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p =>
    (continuous_apply p.2.2).comp ((continuous_apply p.2.1).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun p => continuous_pi fun r =>
    continuous_pi fun j => continuous_apply (⟨p,r,j⟩ : F.RecordSlot)

def bottomHomeo (p : F.BottomSlot) : F.RecordFibre (F.bottomToSlot p) ≃ₜ PrintedCantor := by
  change ((F.diagram p.1).shape (F.bottom p.1)).Entry ≃ₜ PrintedCantor
  let h : ((F.diagram p.1).shape (F.bottom p.1))=.base (show (F.bottom p.1).1=0 from rfl) :=
    shape_at_base _ rfl
  exact h.symm ▸ Homeomorph.refl PrintedCantor

abbrev BottomTail {n : ℕ} (e : Fin n↪F.BottomSlot) :=
  ∀ p : {p : F.RecordSlot // p∉range (e.trans F.bottomToSlot)},F.RecordFibre p.1

def bottomSplit {n : ℕ} (e : Fin n↪F.BottomSlot) :
    F.Space ≃ₜ (Fin n→PrintedCantor)×F.BottomTail e :=
  F.recordSpace.trans (printedFinitePiPayloadSplit (e.trans F.bottomToSlot)
    (fun i=>F.bottomHomeo (e i)))

theorem bottomSplit_reads {n : ℕ} (e : Fin n↪F.BottomSlot) (x : F.Space) (i : Fin n) :
    (F.bottomSplit e x).1 i=printedRawBase (F.schedule (e i).1)
      (x (e i).1) (F.bottom (e i).1) rfl (e i).2 := by
  change F.bottomHomeo (e i) (x (e i).1 (F.bottom (e i).1) (e i).2) = _
  unfold bottomHomeo printedRawBase
  have eq (s : Shape (F.bottom (e i).1))
      (h : s=.base (show (F.bottom (e i).1).1=0 from rfl)) (d : s.Entry) :
      (Eq.ndrec (a:=Shape.base (show (F.bottom (e i).1).1=0 from rfl))
        (motive:=fun t : Shape (F.bottom (e i).1)=>t.Entry ≃ₜ PrintedCantor)
        (Homeomorph.refl PrintedCantor) h.symm) d=Eq.mp (congrArg Shape.Entry h) d := by
    subst s
    rfl
  exact eq _ (shape_at_base _ rfl) _

theorem bottomTail_polish [Countable M] {n : ℕ} (e : Fin n↪F.BottomSlot) :
    PolishSpace (F.BottomTail e) := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (p : F.RecordSlot) : PolishSpace (F.RecordFibre p) := shapeEntryPolish _
  infer_instance

theorem bottomTail_nonempty {n : ℕ} (e : Fin n↪F.BottomSlot) :
    Nonempty (F.BottomTail e) :=
  ⟨fun p=>distinctEntry ((F.diagram p.1.1).shape p.1.2.1) p.1.2.2⟩

def parameterBottomSplit {Z : Type w} [TopologicalSpace Z] {n : ℕ} (e : Fin n↪F.BottomSlot) :
    Z×F.Space ≃ₜ (Z×(Fin n→PrintedCantor)) × F.BottomTail e :=
  ((Homeomorph.refl Z).prodCongr (F.bottomSplit e)).trans (Homeomorph.prodAssoc _ _ _).symm

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.bottomSplit_reads
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.bottomTail_polish

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

theorem printedPayload_restrict_open {I : Type u} {J : Type v} (e : J↪I) :
    IsOpenMap (fun y : I→PrintedCantor=>fun j=>y (e j)) := by
  let split := Homeomorph.piEquivPiSubtypeProd (fun i : I=>i∈range e) (fun _=>PrintedCantor)
  let relabel := Homeomorph.piCongrLeft (Y:=fun _ : range e=>PrintedCantor)
    (Equiv.ofInjective e e.injective)
  exact relabel.symm.isOpenMap.comp (isOpenMap_fst.comp split.isOpenMap)

set_option maxHeartbeats 700000 in
/-- Joint finite selection on arbitrary genuine open parameter patches.
Every injective tuple uses the *same* retained open set of parameters. -/
theorem printedParamWordBank_exact_finite_stage {Z : Type w} [TopologicalSpace Z]
    [PolishSpace Z] {I : Type v} [Finite I] (r : ℕ)
    (U : Set (Z×(Fin r→PrintedCantor))) (oU : IsOpen U) (dU : Dense U)
    (V : Set Z) (oV : IsOpen V) (nV : V.Nonempty)
    (O : I→Set PrintedCantor) (hO : ∀ i, IsOpen (O i) ∧ (O i).Nonempty) (N : ℕ) :
    ∃ W : Set Z, IsOpen W ∧ W.Nonempty ∧ W⊆V ∧
      ∃ m≥N, ∃ c : I→PrintedCantor,
        (∀ i,printedCantorPrefix (c i) m⊆O i) ∧
        (∀ i j,i≠j → Disjoint (printedCantorPrefix (c i) m) (printedCantorPrefix (c j) m)) ∧
        ∀ z∈W,∀ y : I→PrintedCantor,(∀ i,y i∈printedCantorPrefix (c i) m) →
          ∀ e : Fin r↪I,(z, (fun v=>y (e v)))∈U := by
  let test (e : Fin r↪I) := (fun p : Z×(I→PrintedCantor)=>(p.1,fun j=>p.2 (e j))) ⁻¹' U
  have hTest (e : Fin r↪I) : IsOpen (test e) ∧ Dense (test e) :=
    ⟨oU.preimage (continuous_fst.prodMk (continuous_pi fun j=>(continuous_apply (e j)).comp continuous_snd)),
     dU.preimage (IsOpenMap.id.prodMap (printedPayload_restrict_open e))⟩
  let _ : PolishSpace PrintedCantor := PolishSpace.mk
  let ok := ⋂ e,test e
  have oOk : IsOpen ok := isOpen_iInter_of_finite fun e=>(hTest e).1
  have dOk : Dense ok := dense_iInter_of_isOpen (fun e=>(hTest e).1) (fun e=>(hTest e).2)
  let box := (univ : Set I).pi O
  have oBox : IsOpen box := isOpen_set_pi finite_univ fun i _=>(hO i).1
  have nBox : box.Nonempty :=
    ⟨fun i=>(hO i).2.choose,fun i _=>(hO i).2.choose_spec⟩
  obtain ⟨⟨z,x⟩,hBox,hzx⟩ := dOk.inter_open_nonempty (V×ˢbox) (oV.prod oBox) (nV.prod nBox)
  obtain ⟨R,P,oR,oP,zR,xP,hRP⟩ := isOpen_prod_iff.mp oOk z x hzx
  obtain ⟨F,A,hA,hClose⟩ := isOpen_pi_iff.mp oP x xP
  let O' (i : I) := if i∈F then O i ∩ A i else O i
  have hO' (i : I) : IsOpen (O' i) ∧ (O' i).Nonempty := by
    by_cases hi : i∈F
    · simpa only [O',ite_eq_left hi] using
        (show IsOpen (O i∩A i) ∧ (O i∩A i).Nonempty from
          ⟨(hO i).1.inter (hA i hi).1,⟨x i,hBox.2 i (mem_univ _),(hA i hi).2⟩⟩)
    · simpa only [O',ite_eq_right hi] using hO i
  have hOSub (i : I) : O' i⊆O i := by
    by_cases hi : i∈F
    · simpa only [O',ite_eq_left hi] using inter_subset_left (s:=O i) (t:=A i)
    · simp [O',hi]
  have hAsub (y : I→PrintedCantor) (hy : ∀ i,y i∈O' i) : y∈P := by
    apply hClose
    intro i hi
    have h := hy i
    change y i∈(if i∈F then O i∩A i else O i) at h
    exact (ite_eq_left hi ▸ h).2
  obtain ⟨m,hm,c,hc,hd,_⟩ := printedWordBank_exact_finite_stage (I:=I) (J:=Empty)
    (fun j=>j.elim) (fun j=>j.elim) (fun j=>j.elim) O' hO' N
  let W := V∩R
  refine ⟨W,oV.inter oR,⟨z,hBox.1,zR⟩,inter_subset_left,m,hm,c,
    fun i=>(hc i).trans (hOSub i),hd,?_⟩
  intro z hz y hy e
  have hzY : (z,y)∈R×ˢP := ⟨hz.2,hAsub y (fun i=>hc i (hy i))⟩
  exact mem_iInter.mp (hRP hzY) e

#print axioms printedPayload_restrict_open
#print axioms printedParamWordBank_exact_finite_stage

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

def ParamWordBankTaskTest (n : ℕ) : ℕ := (Nat.unpair n).1
def ParamWordBankTaskBasis (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).2).2

theorem paramWordBank_schedule (j d k : ℕ) :
    ∃ n≥d, ParamWordBankTaskTest n=j ∧ ParamWordBankTaskBasis n=k := by
  let n := Nat.pair j (Nat.pair d k)
  exact ⟨n,(Nat.left_le_pair d k).trans (Nat.right_le_pair j (Nat.pair d k)),
    by simp [n,ParamWordBankTaskTest],by simp [n,ParamWordBankTaskBasis]⟩

abbrev WordBankGeometricStage (O : ℕ→Set PrintedCantor) (n : ℕ) :=
  PrintedWordBankStage (fun _=>0) (fun _=>univ) O n

structure ParamWordBankPlan (Z : Type u) [TopologicalSpace Z] where
  arity : ℕ→ℕ
  test : ∀ j,Set (Z×(Fin (arity j)→PrintedCantor))
  htest : ∀ j,IsOpen (test j) ∧ Dense (test j)
  pool : ℕ→Set PrintedCantor
  hpool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty
  basis : ℕ→Set Z
  hbasis : ∀ k,IsOpen (basis k) ∧ (basis k).Nonempty
  basis_refines : ∀ V : Set Z,IsOpen V → V.Nonempty → ∃ k,basis k⊆V

theorem paramWordBank_exists_basis (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] [Nonempty Z] :
    ∃ V : ℕ→Set Z,(∀ k,IsOpen (V k) ∧ (V k).Nonempty) ∧
      (∀ U : Set Z,IsOpen U → U.Nonempty → ∃ k,V k⊆U) := by
  let B := countableBasis Z
  let _ : Countable B := (countable_countableBasis Z).to_subtype
  let _ : Encodable B := Encodable.ofCountable B
  let V (n : ℕ) := ((Encodable.decode (α:=B) n).map Subtype.val).getD univ
  refine ⟨V,?_,?_⟩
  · intro k
    unfold V
    cases Encodable.decode (α:=B) k with
    | none => exact ⟨isOpen_univ,univ_nonempty⟩
    | some b => exact ⟨isOpen_of_mem_countableBasis b.property,nonempty_of_mem_countableBasis b.property⟩
  · rintro U oU ⟨x,hx⟩
    obtain ⟨W,hW,_,hSub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hx oU
    let k : B := ⟨W,hW⟩
    exact ⟨Encodable.encode k,by simpa [V,Encodable.encodek] using hSub⟩

namespace ParamWordBankPlan

variable {Z : Type u} [TopologicalSpace Z] [PolishSpace Z]

structure Frame (D : ParamWordBankPlan Z) (n : ℕ) where
  geometry : WordBankGeometricStage D.pool n
  patch : Set Z
  patch_open : IsOpen patch
  patch_nonempty : patch.Nonempty
  patch_inside : patch⊆D.basis (ParamWordBankTaskBasis n)
  passes : ∀ z∈patch,∀ y : PrintedWordBankLeaf n→PrintedCantor,
    (∀ q,y q∈geometry.cell q) →
    ∀ e : Fin (D.arity (ParamWordBankTaskTest n))↪PrintedWordBankLeaf n,
    (z,fun j=>y (e j))∈D.test (ParamWordBankTaskTest n)

theorem first (D : ParamWordBankPlan Z) : Nonempty (D.Frame 0) := by
  obtain ⟨W,oW,nW,hW,m,hm,c,hC,hD,hU⟩ := printedParamWordBank_exact_finite_stage
    (I:=PrintedWordBankLeaf 0) (D.arity (ParamWordBankTaskTest 0))
    (D.test (ParamWordBankTaskTest 0)) (D.htest _).1 (D.htest _).2
    (D.basis (ParamWordBankTaskBasis 0)) (D.hbasis _).1 (D.hbasis _).2
      (fun q=>D.pool q.1.1) (fun q=>D.hpool q.1.1) 1
  exact ⟨⟨⟨m,hm,c,hC,hD,fun _ _ _ _=>mem_univ _⟩,W,oW,nW,hW,hU⟩⟩

theorem next_exists (D : ParamWordBankPlan Z) (n : ℕ) (A : D.Frame n) :
    ∃ B : D.Frame (n+1), A.geometry.Extends B.geometry := by
  let O (q : PrintedWordBankLeaf (n+1)) :=
    if h : q.1.1<n+1 then A.geometry.cell (printedWordBankLeafParent n q h) else D.pool q.1.1
  have hO (q : PrintedWordBankLeaf (n+1)) : IsOpen (O q) ∧ (O q).Nonempty := by
    by_cases h : q.1.1<n+1
    · rw [show O q=A.geometry.cell (printedWordBankLeafParent n q h) from dite_eq_left h]
      exact ⟨(printedCantorPrefix_isClopen _ _).2,⟨_,A.geometry.center_mem _⟩⟩
    · rw [show O q=D.pool q.1.1 from dite_eq_right h]
      exact D.hpool _
  obtain ⟨W,oW,nW,hW,m,hm,c,hC,hD,hU⟩ := printedParamWordBank_exact_finite_stage
    (I:=PrintedWordBankLeaf (n+1)) (D.arity (ParamWordBankTaskTest (n+1)))
    (D.test (ParamWordBankTaskTest (n+1))) (D.htest _).1 (D.htest _).2
    (D.basis (ParamWordBankTaskBasis (n+1))) (D.hbasis _).1 (D.hbasis _).2 O hO (n+2)
  have hPool (q : PrintedWordBankLeaf (n+1)) :
      printedCantorPrefix (c q) m⊆D.pool q.1.1 := by
    by_cases h : q.1.1<n+1
    · apply (hC q).trans
      rw [show O q=A.geometry.cell (printedWordBankLeafParent n q h) from dite_eq_left h]
      exact A.geometry.inside (printedWordBankLeafParent n q h)
    · exact (show O q=D.pool q.1.1 from dite_eq_right h) ▸ hC q
  refine ⟨⟨⟨m,hm,c,hPool,hD,fun _ _ _ _=>mem_univ _⟩,W,oW,nW,hW,hU⟩,?_⟩
  intro q h
  exact (show O q=A.geometry.cell (printedWordBankLeafParent n q h) from dite_eq_left h) ▸ hC q

def stage (D : ParamWordBankPlan Z) (n : ℕ) : D.Frame n :=
  match n with
  | 0 => Classical.choice D.first
  | n+1 => (D.next_exists n (D.stage n)).choose

theorem stage_extends (D : ParamWordBankPlan Z) (n : ℕ) :
    (D.stage n).geometry.Extends (D.stage (n+1)).geometry :=
  (D.next_exists n (D.stage n)).choose_spec

theorem branch_inclusion (D : ParamWordBankPlan Z) (m n N : ℕ) (x : PrintedCantor)
    (hm : m≤n) (hn : n≤N) :
    (D.stage N).geometry.cell (printedWordBankInputLeaf N m (hm.trans hn) x) ⊆
      (D.stage n).geometry.cell (printedWordBankInputLeaf n m hm x) := by
  induction N,hn using Nat.le_induction with
  | base => exact fun _ hz=>hz
  | succ N hn ih =>
    apply Subset.trans ((D.stage_extends N) (printedWordBankInputLeaf (N+1) m
      (hm.trans (hn.trans (Nat.le_succ _))) x) (Nat.lt_succ_of_le (hm.trans hn)))
    exact ih

def code (D : ParamWordBankPlan Z) (m : ℕ) (x : PrintedCantor) : PrintedCantor :=
  fun j=> (D.stage (max m j)).geometry.center
    (printedWordBankInputLeaf (max m j) m (le_max_left ..) x) j

theorem code_mem_branch (D : ParamWordBankPlan Z) (m n : ℕ)
    (x : PrintedCantor) (hm : m≤n) :
    D.code m x∈(D.stage n).geometry.cell (printedWordBankInputLeaf n m hm x) := by
  intro j hj
  let N := max m j
  let q := printedWordBankInputLeaf n m hm x
  let q' := printedWordBankInputLeaf N m (le_max_left ..) x
  change (D.stage N).geometry.center q' j=(D.stage n).geometry.center q j
  by_cases hh : n≤N
  · exact (D.branch_inclusion m n N x hm hh ((D.stage N).geometry.center_mem q')) j hj
  · have hn : N≤n := (lt_of_not_ge hh).le
    have hl : j<(D.stage N).geometry.depth := (Nat.lt_succ_of_le (le_max_right m j)).trans_le
      (D.stage N).geometry.long
    exact ((D.branch_inclusion m N n x (le_max_left ..) hn ((D.stage n).geometry.center_mem q)) j hl).symm

theorem code_inside (D : ParamWordBankPlan Z) (m : ℕ) (x : PrintedCantor) :
    D.code m x∈D.pool m := (D.stage m).geometry.inside _ (D.code_mem_branch m m x le_rfl)

theorem code_continuous (D : ParamWordBankPlan Z) (m : ℕ) : Continuous (D.code m) := by
  apply continuous_pi
  intro j
  let N := max m j
  let f := fun u : Fin N→Bool =>
    (D.stage N).geometry.center (⟨m,Nat.lt_succ_of_le (le_max_left ..)⟩,u) j
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp (continuous_pi fun v=>continuous_apply v.1)

theorem eventual_distinctLeaves {r : ℕ} (x : Fin r→ℕ×PrintedCantor) (h : Injective x) :
    ∃ N, ∀ n≥N, ∃ e : Fin r↪PrintedWordBankLeaf n,
      ∀ q,∃ m_le : (x q).1≤n, e q=printedWordBankInputLeaf n (x q).1 m_le (x q).2 := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ q : Fin r,(x q).1≤n :=
    eventually_all.mpr fun q=>eventually_ge_atTop _
  have hDist : ∀ᶠ n : ℕ in atTop,∀ q v : Fin r, ∀ hq : (x q).1≤n,∀ hv : (x v).1≤n,q≠v →
      printedWordBankInputLeaf n (x q).1 hq (x q).2≠printedWordBankInputLeaf n (x v).1 hv (x v).2 := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro v
    by_cases hqv : q=v
    · exact Eventually.of_forall fun _ _ _ hne=>(hne hqv).elim
    have hne : x q≠x v := fun e=>hqv (h e)
    by_cases ha : (x q).1=(x v).1
    · obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i,(x q).2 i=(x v).2 i from
        fun hEq=>hne (Prod.ext ha (funext hEq)))
      exact (eventually_gt_atTop i).mono fun n hn _ _ _ he=>
        hi (congrFun (Prod.mk.inj he).2 ⟨i,hn⟩)
    · exact Eventually.of_forall fun _ _ _ _ e=>ha (congrArg (fun p : PrintedWordBankLeaf _=>p.1.1) e)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hDist)
  refine ⟨N,fun n hn=>?_⟩
  let e : Fin r↪PrintedWordBankLeaf n :=
    ⟨fun q=>printedWordBankInputLeaf n (x q).1 ((hN n hn).1 q) (x q).2,
      fun q v e=>Classical.byContradiction fun h=>(hN n hn).2 q v _ _ h e⟩
  exact ⟨e,fun q=>⟨(hN n hn).1 q,rfl⟩⟩

theorem code_injective (D : ParamWordBankPlan Z) :
    Injective (fun u : ℕ×PrintedCantor=>D.code u.1 u.2) := by
  intro u v e
  by_contra h
  let x : Fin 2→ℕ×PrintedCantor := ![u,v]
  have hx : Injective x := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h he).elim | exact (h he.symm).elim
  obtain ⟨N,hN⟩ := eventual_distinctLeaves x hx
  obtain ⟨p,hp⟩ := hN N le_rfl
  obtain ⟨h0,e0⟩ := hp 0
  obtain ⟨h1,e1⟩ := hp 1
  have hA := D.code_mem_branch u.1 N u.2 h0
  have hB := D.code_mem_branch v.1 N v.2 h1
  change p 0=printedWordBankInputLeaf N u.1 h0 u.2 at e0
  change p 1=printedWordBankInputLeaf N v.1 h1 v.2 at e1
  rw [←e0] at hA
  rw [←e1] at hB
  have h01 : (0 : Fin 2)≠1 := by decide
  change D.code u.1 u.2=D.code v.1 v.2 at e
  rw [←e] at hB
  exact Set.disjoint_left.mp ((D.stage N).geometry.distinct _ _ (p.injective.ne h01)) hA hB

def goodPatch (D : ParamWordBankPlan Z) (j d : ℕ) : Set Z :=
  ⋃ n, ⋃ (_ : d≤n ∧ ParamWordBankTaskTest n=j),(D.stage n).patch

theorem goodPatch_open (D : ParamWordBankPlan Z) (j d : ℕ) : IsOpen (D.goodPatch j d) :=
  isOpen_iUnion fun n=>isOpen_iUnion fun _=>(D.stage n).patch_open

theorem goodPatch_dense (D : ParamWordBankPlan Z) (j d : ℕ) : Dense (D.goodPatch j d) := by
  apply dense_iff_inter_open.mpr
  intro O oO nO
  obtain ⟨k,hk⟩ := D.basis_refines O oO nO
  obtain ⟨n,hn,hj,e⟩ := paramWordBank_schedule j d k
  obtain ⟨z,hz⟩ := (D.stage n).patch_nonempty
  have hr := (D.stage n).patch_inside hz
  rw [e] at hr
  exact ⟨z,hk hr,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨hn,hj⟩,hz⟩⟩⟩

def goodParameters (D : ParamWordBankPlan Z) : Set Z := ⋂ (p : ℕ×ℕ),D.goodPatch p.1 p.2

theorem goodParameters_gdelta_dense (D : ParamWordBankPlan Z) :
    IsGδ D.goodParameters ∧ Dense D.goodParameters :=
  ⟨IsGδ.iInter (fun p=>(D.goodPatch_open p.1 p.2).isGδ),
    dense_iInter_of_isOpen (fun p=>D.goodPatch_open p.1 p.2) (fun p=>D.goodPatch_dense p.1 p.2)⟩

theorem goodParameters_supports (D : ParamWordBankPlan Z) {z : Z} (hz : z∈D.goodParameters)
    (j : ℕ) (x : Fin (D.arity j)→ℕ×PrintedCantor) (hx : Injective x) :
    (z,fun q=>D.code (x q).1 (x q).2)∈D.test j := by
  obtain ⟨N,hN⟩ := eventual_distinctLeaves x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hz (j,N))
  obtain ⟨⟨hn,hj⟩,hW⟩ := mem_iUnion.mp hn
  change ParamWordBankTaskTest n=j at hj
  subst j
  obtain ⟨e,he⟩ := hN n hn
  let C := (D.stage n).geometry
  let w := fun q=>D.code (x q).1 (x q).2
  let y (p : PrintedWordBankLeaf n) := if h : p∈range e then w h.choose else C.center p
  have hy (q : Fin (D.arity (ParamWordBankTaskTest n))) : y (e q)=w q := by
    let h : e q∈range e := mem_range_self q
    rw [show y (e q)=w h.choose from dite_eq_left h]
    exact congrArg w (e.injective h.choose_spec)
  have hY (p : PrintedWordBankLeaf n) : y p∈C.cell p := by
    by_cases hp : p∈range e
    · obtain ⟨q,rfl⟩ := hp
      obtain ⟨hm,he⟩ := he q
      rw [hy q,he]
      exact D.code_mem_branch (x q).1 n (x q).2 hm
    · rw [show y p=C.center p from dite_eq_right hp]
      exact C.center_mem p
  have hTest := (D.stage n).passes z hW y hY e
  have eq : (fun q=>y (e q))=w := funext hy
  rwa [eq] at hTest

theorem parametric_bottom_word_code (D : ParamWordBankPlan Z) :
    ∃ B : Set Z, IsGδ B ∧ Dense B ∧ ∃ Q : PrintedBottomWordCode,
      (∀ m n p,Q.encode m n p∈D.pool m) ∧
      ∀ z∈B,∀ j (m n : Fin (D.arity j)→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
        Injective (fun q=>Q.encode (m q) (n q) (w q)) →
        (z,fun q=>Q.encode (m q) (n q) (w q))∈D.test j := by
  let Q := printedBottomCodeFromBank D.code D.code_injective D.code_continuous
  refine ⟨D.goodParameters,D.goodParameters_gdelta_dense.1,D.goodParameters_gdelta_dense.2,Q,?_,?_⟩
  · exact fun _ _ _=>D.code_inside _ _
  · intro z hz j m n w hi
    let x (q : Fin (D.arity j)) := (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))
    have hX : Injective x := by
      intro u v e
      apply hi
      exact congrArg (fun p : ℕ×PrintedCantor=>D.code p.1 p.2) e
    exact D.goodParameters_supports hz j x hX

end ParamWordBankPlan

#print axioms ParamWordBankPlan.goodParameters_supports
#print axioms ParamWordBankPlan.parametric_bottom_word_code

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Countably many families of genuine product-chart sections, with a
possibly different remaining chart in each test. -/
theorem parametric_section_dictionary
    {Z : Type u} [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z]
    {I : Type v} [Countable I]
    (arity : I→ℕ) (Tail : I→Type w)
    [∀ i,TopologicalSpace (Tail i)] [∀ i,SecondCountableTopology (Tail i)]
    (Test : ∀ i,Set ((Z×(Fin (arity i)→PrintedCantor))×Tail i))
    (hOpen : ∀ i,IsOpen (Test i)) (hDense : ∀ i,Dense (Test i))
    (pool : ℕ→Set PrintedCantor) (hPool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ (Q : PrintedBottomWordCode) (B : Set Z), Dense B ∧ IsGδ B ∧
      (∀ m n w,Q.encode m n w∈pool m) ∧
      ∀ z∈B,∀ i (m n : Fin (arity i)→ℕ) (w : ∀ j,Fin (n j)→PrintedCantor),
        Injective (fun j=>Q.encode (m j) (n j) (w j)) →
        Dense {y | ((z,fun j=>Q.encode (m j) (n j) (w j)),y)∈Test i} := by
  let U : I→Type w := fun i=>countableBasis (Tail i)
  let _ (i : I) : Countable (U i) := (countable_countableBasis _).to_subtype
  let J := Σ i, U i
  let _ : Nonempty (Option J) := ⟨none⟩
  obtain ⟨ind,hInd⟩ := exists_surjective_nat (Option J)
  let ar : Option J→ℕ := fun j=>j.elim 0 (fun j=>arity j.1)
  let tests : ∀ j : Option J,Set (Z×(Fin (ar j)→PrintedCantor))
    | none => univ
    | some j => printedSectionOpenTest (Test j.1) j.2.1
  have good (j : Option J) : IsOpen (tests j) ∧ Dense (tests j) := by
    cases j with
    | none => exact ⟨isOpen_univ,dense_univ⟩
    | some j =>
      exact printedSectionOpenTest_dense_open (hOpen j.1) (hDense j.1)
        (isOpen_of_mem_countableBasis j.2.2) (nonempty_of_mem_countableBasis j.2.2)
  obtain ⟨V,hV,hBasis⟩ := paramWordBank_exists_basis Z
  let D : ParamWordBankPlan Z := ⟨ar∘ind,fun i=>tests (ind i),fun i=>good (ind i),pool,hPool,V,hV,hBasis⟩
  obtain ⟨B,hB,hD,Q,hQ,hTest⟩ := D.parametric_bottom_word_code
  refine ⟨Q,B,hD,hB,hQ,?_⟩
  intro z hz i m n w hDistinct
  apply printedGoodSection_of_basis
  intro O hO
  have hAll (j : Option J) : ∀ (m n : Fin (ar j)→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
      Injective (fun q=>Q.encode (m q) (n q) (w q)) →
      (z,fun q=>Q.encode (m q) (n q) (w q))∈tests j := by
    obtain ⟨k,rfl⟩ := hInd j
    exact hTest z hz k
  exact hAll (some ⟨i,⟨O,hO⟩⟩) m n w hDistinct

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.parametric_section_dictionary

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z]

abbrev BottomAssignment := Σ n : ℕ, Fin n↪F.BottomSlot

def ParameterTestSupports (O : ℕ→Set (Z×F.Space)) (Q : PrintedBottomWordCode) (z : Z) : Prop :=
  ∀ (j n : ℕ) (e : Fin n↪F.BottomSlot) (m l : Fin n→ℕ) (w : ∀ i,Fin (l i)→PrintedCantor),
    Injective (fun i=>Q.encode (m i) (l i) (w i)) →
    Dense {p : F.BottomTail e | (z,(F.bottomSplit e).symm ((fun i=>Q.encode (m i) (l i) (w i)),p))∈O j}

set_option maxHeartbeats 2300000 in
theorem parameter_single_dictionary (O : ℕ→Set (Z×F.Space))
    (hOpen : ∀ j,IsOpen (O j)) (hDense : ∀ j,Dense (O j))
    (pool : ℕ→Set PrintedCantor) (hPool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ (Q : PrintedBottomWordCode) (B : Set Z), Dense B ∧ IsGδ B ∧
      (∀ m n w,Q.encode m n w∈pool m) ∧ ∀ z∈B,F.ParameterTestSupports O Q z := by
  let I := ℕ×F.BottomAssignment
  let _ (n : ℕ) : Countable (Fin n ↪ F.BottomSlot) := Function.Injective.countable
    (f:=fun e : Fin n↪F.BottomSlot => (e : Fin n→F.BottomSlot))
    (fun _ _ e=>Function.Embedding.ext (congrFun e))
  let _ : Countable I := inferInstance
  let ar (i : I) := i.2.1
  let Tail (i : I) := F.BottomTail i.2.2
  let _ (i : I) : PolishSpace (Tail i) := F.bottomTail_polish i.2.2
  let T (i : I) : Set ((Z×(Fin (ar i)→PrintedCantor))×Tail i) :=
    ((F.parameterBottomSplit i.2.2).symm) ⁻¹' O i.1
  have openT (i : I) : IsOpen (T i) := (hOpen i.1).preimage (F.parameterBottomSplit i.2.2).continuous_symm
  have denseT (i : I) : Dense (T i) := (F.parameterBottomSplit i.2.2).symm.isOpenQuotientMap.dense_preimage_iff.mpr (hDense i.1)
  obtain ⟨Q,B,hB,hG,hQ,hTest⟩ := parametric_section_dictionary ar Tail T openT denseT pool hPool
  exact ⟨Q,B,hB,hG,hQ,fun z hz j n e=>hTest z hz (j,⟨n,e⟩)⟩

def readBottom (x : F.Space) (p : F.BottomSlot) : PrintedCantor :=
  printedRawBase (F.schedule p.1) (x p.1) (F.bottom p.1) rfl p.2

omit [Countable M] [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z] in
theorem jointly_hit_with_frozen_bottom
    (Q : PrintedBottomWordCode) (z : Z) (O : ℕ→Set (Z×F.Space))
    (hQ : F.ParameterTestSupports O Q z) (i : ℕ)
    (old : F.Space) (U : Finset F.BottomSlot) (V : Set F.Space)
    (hV : IsOpen V) (hOld : old∈V)
    (hCode : ∀ p∈U, ∃ m n w,F.readBottom old p=Q.encode m n w)
    (hDistinct : Set.InjOn (F.readBottom old) U) :
    ∃ y∈V,(z,y)∈O i ∧ ∀ p∈U,F.readBottom y p=F.readBottom old p := by
  let em := (Fintype.equivFin (↥U)).symm
  let e : Fin (Fintype.card (↥U))↪F.BottomSlot :=
    em.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let split := F.bottomSplit e
  let payload := (split old).1
  have hEnum (j) : e j∈U := (em j).2
  have hRange (p : F.BottomSlot) (hp : p∈U) : ∃ j,e j=p :=
    ⟨em.symm ⟨p,hp⟩,congrArg Subtype.val (em.apply_symm_apply _)⟩
  have hEq (x : F.Space) (j) : (split x).1 j=F.readBottom x (e j) := F.bottomSplit_reads e x j
  have hCode' (j) : ∃ m n w,payload j=Q.encode m n w := by
    obtain ⟨m,n,w,he⟩ := hCode _ (hEnum j)
    exact ⟨m,n,w,(hEq old j).trans he⟩
  choose m n w he using hCode'
  have hp : payload=(fun j=>Q.encode (m j) (n j) (w j)) := funext he
  have hi : Injective (fun j=>Q.encode (m j) (n j) (w j)) := by
    rw [←hp]
    intro j k h
    exact e.injective (hDistinct (hEnum j) (hEnum k) ((hEq old j).symm.trans (h.trans (hEq old k))))
  have hD : Dense {p : F.BottomTail e | (z,split.symm (payload,p))∈O i} := by
    rw [hp]
    exact hQ i _ e m n w hi
  let W := {p : F.BottomTail e | split.symm (payload,p)∈V}
  have hW : IsOpen W := hV.preimage (split.continuous_symm.comp (continuous_const.prodMk continuous_id))
  have hN : W.Nonempty := ⟨(split old).2,by
    change split.symm ((split old).1,(split old).2)∈V
    simpa only [Prod.eta,split.symm_apply_apply] using hOld⟩
  obtain ⟨p,hpW,hpO⟩ := hD.inter_open_nonempty W hW hN
  let y := split.symm (payload,p)
  refine ⟨y,hpW,hpO,?_⟩
  intro t ht
  obtain ⟨k,rfl⟩ := hRange t ht
  rw [←hEq y k,←hEq old k]
  change (split (split.symm (payload,p))).1 k=payload k
  rw [split.apply_symm_apply]

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.parameter_single_dictionary
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.jointly_hit_with_frozen_bottom

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def factorWordCode (Q : PrintedBottomWordCode) (i : ℕ) : PrintedBottomWordCode where
  encode m n w := Q.encode (Nat.pair i m) n w
  continuous_slice m n := Q.continuous_slice _ _
  disjoint_slices m n j k h := Q.disjoint_slices _ _ _ _ (by
    intro eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    have hrs : (i,m)=(i,j) := by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h1
    exact h (Prod.ext (congrArg Prod.snd hrs) h2))
  each_injective m n := Q.each_injective _ _

structure CorpusCoding where
  labels : M↪ℕ
  tag : ∀ m,Rank (F.height m)↪ℕ
  alphabet : ∀ m,PrintedAlphabetEnumerators (F.diagram m)
  truth : M→List ℕ→Bool
  legal : ∀ m i p k, PrintedTrialLegal p →
    ∃ n∈printedLookupCylinderPartition i,k≤n ∧ ∀ t∈p,truth m (printedTrialEval n t.1)=t.2
  distinguishes : ∀ m r ℓ (B C : PrintedRestrictionCode),B≠C →
    ∃ n,truth m (printedLookupKey (tag m) r (n::ℓ) B)≠truth m (printedLookupKey (tag m) r (n::ℓ) C)

theorem exists_corpusCoding [Countable M] : Nonempty F.CorpusCoding := by
  obtain ⟨lab,hl⟩ := Countable.exists_injective_nat M
  choose tag htag using fun m => @Countable.exists_injective_nat (Rank (F.height m)) (F.count m)
  let tag' (m : M) : Rank (F.height m)↪ℕ := ⟨tag m,htag m⟩
  choose truth hLegal hTrace using fun m=>printedStrongLookup_gives_actualTable (tag' m)
    printedLookupCylinderPartition printedLookupCylinderPartition_infinite
  let E (m : M) : PrintedAlphabetEnumerators (F.diagram m) :=
    Classical.choice (printedAlphabetEnumerators_exist (F.diagram m) (F.count m))
  exact ⟨⟨⟨lab,hl⟩,tag',E,truth,hLegal,hTrace⟩⟩

namespace CorpusCoding
variable {F} (C : F.CorpusCoding)

def wordCode (Q : PrintedBottomWordCode) (m : M) := factorWordCode Q (C.labels m)

def table (m : M) (r : Rank (F.height m)) (l : List ℕ) (w : PrintedRestrictionCode) :=
  C.truth m (printedLookupKey (C.tag m) r l w)

def source (Q : PrintedBottomWordCode) (x : F.Space) : F.Space := fun m=>
  printedConcreteMasterCorpus (F.schedule m) (F.count m) (C.tag m) (C.alphabet m) (C.wordCode Q m)
    (C.table m) (x m)

theorem wordCode_pool (Q : PrintedBottomWordCode)
    (hQ : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (m : M) (p j n : ℕ) (w : Fin n→PrintedCantor) (hj : j∈printedLookupCylinderPartition p) :
    (C.wordCode Q m).encode j n w∈printedLookupPool p := by
  have he : (Nat.unpair j).1=p := hj
  simpa [wordCode,factorWordCode,Nat.unpair_pair,he] using hQ (Nat.pair (C.labels m) j) n w

theorem source_bottom_coded (Q : PrintedBottomWordCode) (x : F.Space) (p : F.BottomSlot) :
    ∃ j n w,F.readBottom (C.source Q x) p=Q.encode (Nat.pair (C.labels p.1) j) n w :=
  printedActualCorpus_base_is_coded (S:=F.schedule p.1)
    (F.count p.1) (C.tag p.1) (C.alphabet p.1) (C.wordCode Q p.1) (C.truth p.1)
    (x p.1) (F.bottom p.1) rfl p.2

theorem source_bottom_injective (Q : PrintedBottomWordCode) (x : F.Space) :
    Injective (F.readBottom (C.source Q x)) := by
  rintro ⟨m,i⟩ ⟨l,j⟩ eq
  obtain ⟨d,n,w,hm⟩ := C.source_bottom_coded Q x (m,i)
  obtain ⟨d',n',w',hl⟩ := C.source_bottom_coded Q x (l,j)
  have ee := hm.symm.trans (eq.trans hl)
  have hp : (Nat.pair (C.labels m) d,n)=(Nat.pair (C.labels l) d',n') := by
    by_contra h
    exact Set.disjoint_left.mp (Q.disjoint_slices _ _ _ _ h)
      (mem_range_self w) ⟨w',ee.symm⟩
  have e0 : (C.labels m,d)=(C.labels l,d') := by
    simpa only [Nat.unpair_pair] using congrArg Nat.unpair (congrArg Prod.fst hp)
  have e : m=l := C.labels.injective (congrArg Prod.fst e0)
  subst l
  have e' : i=j := printedActualCorpus_raw_base_injective (S:=F.schedule m)
      (F.count m) (C.tag m) (C.alphabet m) (C.wordCode Q m) (C.truth m) (C.distinguishes m)
      (x m) (F.bottom m) rfl eq
  exact congrArg (Prod.mk m) e'

theorem source_generic_prefix (Q : PrintedBottomWordCode) (x y : F.Space) (m : M) :
    (C.source Q x) m∈printedGenericDiagrams (F.diagram m) ∧
      ∀ j,Interval.Prefix (F.diagram m) j ((C.source Q x) m) ((C.source Q y) m) ↔
        Interval.Prefix (F.diagram m) j (x m) (y m) :=
  ⟨printedConcreteMasterCorpus_mem_generic (F.schedule m) (F.count m) (C.tag m) (C.alphabet m)
    (C.wordCode Q m) (C.table m) (C.distinguishes m) (x m),
   fun j=> printedConcreteMasterCorpus_prefix_iff (F.schedule m) (F.count m) (C.tag m)
    (C.alphabet m) (C.wordCode Q m) (C.table m) (C.distinguishes m) j (x m) (y m)⟩

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.exists_corpusCoding
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.source_bottom_injective
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.source_generic_prefix

universe s t
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

/-- Actual record coordinates in a chart. Bottom coordinates are the
ones equipped with exact payload reads; all other coordinates remain
in the chart's unaltered tail. -/
structure PhysicalPayloadChart where
  Site : Type u
  Fibre : Site→Type v
  topologies : ∀ p,TopologicalSpace (Fibre p)
  polish : ∀ p,@PolishSpace (Fibre p) (topologies p)
  countable : Countable Site
  bottom : Set Site
  homeo : ∀ p∈bottom,@Homeomorph (Fibre p) PrintedCantor (topologies p) inferInstance

namespace PhysicalPayloadChart

variable (F : PhysicalPayloadChart.{u,v})
instance (p : F.Site) : TopologicalSpace (F.Fibre p) := F.topologies p
instance (p : F.Site) : PolishSpace (F.Fibre p) := F.polish p
instance : Countable F.Site := F.countable
abbrev Space := ∀ p : F.Site,F.Fibre p
abbrev BottomSite := ↥F.bottom
abbrev BottomAssignment := Σ n : ℕ, Fin n↪F.BottomSite
abbrev Tail {n : ℕ} (e : Fin n↪F.BottomSite) :=
  ∀ p : {p : F.Site // p∉range (fun i=> (e i).1)},F.Fibre p.1

def split {n : ℕ} (e : Fin n↪F.BottomSite) :
    F.Space ≃ₜ (Fin n→PrintedCantor)×F.Tail e :=
  printedFinitePiPayloadSplit (e.trans ⟨Subtype.val,Subtype.val_injective⟩)
    (fun i=>F.homeo (e i).1 (e i).2)

def read (x : F.Space) (p : F.BottomSite) : PrintedCantor :=
  F.homeo p.1 p.2 (x p.1)

theorem split_read {n : ℕ} (e : Fin n↪F.BottomSite) (x : F.Space) (i : Fin n) :
    (F.split e x).1 i=F.read x (e i) := rfl

theorem countable_assignments : Countable F.BottomAssignment := by
  let _ (n : ℕ) : Countable (Fin n ↪ F.BottomSite) := Function.Injective.countable
    (f:=fun e : Fin n↪F.BottomSite => (e : Fin n→F.BottomSite))
    (fun _ _ e=>Function.Embedding.ext (congrFun e))
  infer_instance

def splitAtParam {Z : Type w} [TopologicalSpace Z] {n : ℕ} (e : Fin n↪F.BottomSite) :
    Z×F.Space ≃ₜ (Z×(Fin n→PrintedCantor))×F.Tail e :=
  ((Homeomorph.refl Z).prodCongr (F.split e)).trans (Homeomorph.prodAssoc _ _ _).symm

/-- A product keeps every record's factor tag, including actual single
records and paired owner records of the same underlying rank. -/
def product {I : Type s} [Countable I] (C : I→PhysicalPayloadChart.{u,v}) :
    PhysicalPayloadChart.{max u s,v} where
  Site := Σ i,(C i).Site
  Fibre p := (C p.1).Fibre p.2
  topologies p := (C p.1).topologies p.2
  polish p := (C p.1).polish p.2
  countable := inferInstance
  bottom := {p | p.2∈(C p.1).bottom}
  homeo p h := (C p.1).homeo p.2 h

def product_split {I : Type s} [Countable I] (C : I→PhysicalPayloadChart.{u,v}) :
    (∀ i,(C i).Space) ≃ₜ (product C).Space where
  toFun x p := x p.1 p.2
  invFun x i p := x ⟨i,p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_pi
    intro p
    exact (continuous_apply p.2 : Continuous (fun f : (C p.1).Space=>f p.2)).comp
      (continuous_apply p.1 : Continuous (fun f : ∀ i,(C i).Space=>f p.1))
  continuous_invFun := by
    change Continuous (fun x : (product C).Space=>fun i : I=>fun p : (C i).Site=>
      (show (C i).Fibre p from x ⟨i,p⟩))
    exact continuous_pi fun i=>continuous_pi fun p=>
      @continuous_apply (product C).Site (product C).Fibre (product C).topologies ⟨i,p⟩

def product_bottom {I : Type s} [Countable I] (C : I→PhysicalPayloadChart.{u,v})
    (i : I) (p : (C i).BottomSite) : (product C).BottomSite := ⟨⟨i,p.1⟩,p.2⟩

theorem product_read {I : Type s} [Countable I] (C : I→PhysicalPayloadChart.{u,v})
    (x : ∀ i,(C i).Space) (i : I) (p : (C i).BottomSite) :
    (product C).read (product_split C x) (product_bottom C i p)=(C i).read (x i) p := rfl

def SupportsAt {Z : Type w} [TopologicalSpace Z] (U : Set (Z×F.Space)) (Q : PrintedBottomWordCode) (z : Z) :=
    ∀ (n : ℕ) (e : Fin n↪F.BottomSite) (m l : Fin n→ℕ) (w : ∀ i,Fin (l i)→PrintedCantor),
      Injective (fun i=>Q.encode (m i) (l i) (w i)) →
      Dense {p : F.Tail e | (z,(F.split e).symm ((fun i=>Q.encode (m i) (l i) (w i)),p))∈U}

theorem parametric_joint_dictionary
    {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z] {I : Type s} [Countable I]
    (C : I→PhysicalPayloadChart.{u,v}) (O : ∀ i,Set (Z×(C i).Space))
    (hOpen : ∀ i,IsOpen (O i)) (hDense : ∀ i,Dense (O i))
    (pool : ℕ→Set PrintedCantor) (hPool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ (Q : PrintedBottomWordCode) (B : Set Z), Dense B ∧ IsGδ B ∧
      (∀ m n w,Q.encode m n w∈pool m) ∧ ∀ z∈B,∀ i,(C i).SupportsAt (O i) Q z := by
  let I' := Σ i,(C i).BottomAssignment
  let _ (i : I) : Countable (C i).BottomAssignment := (C i).countable_assignments
  let _ : Countable I' := inferInstance
  let ar (i : I') := i.2.1
  let Tail (i : I') := (C i.1).Tail i.2.2
  let P (i : I') : Set ((Z×(Fin (ar i)→PrintedCantor))×Tail i) :=
    ((C i.1).splitAtParam i.2.2).symm ⁻¹' O i.1
  have op (i : I') : IsOpen (P i) := (hOpen i.1).preimage ((C i.1).splitAtParam i.2.2).continuous_symm
  have d (i : I') : Dense (P i) := ((C i.1).splitAtParam i.2.2).symm.isOpenQuotientMap.dense_preimage_iff.mpr (hDense i.1)
  obtain ⟨Q,B,hB,hG,hQ,hTest⟩ := parametric_section_dictionary ar Tail P op d pool hPool
  exact ⟨Q,B,hB,hG,hQ,fun z hz i n e=>hTest z hz ⟨i,n,e⟩⟩

end PhysicalPayloadChart
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PhysicalPayloadChart.product_read
#print axioms InvariantsUniversality.Chapter4.Interval.PhysicalPayloadChart.parametric_joint_dictionary

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PhysicalPayloadChart

variable (F : PhysicalPayloadChart.{u,v})
variable {Z : Type w} [TopologicalSpace Z]

theorem hit_frozen_section
    (Q : PrintedBottomWordCode) (U : Set (Z×F.Space)) (z : Z) (hQ : F.SupportsAt U Q z)
    (d : F.Space) (K : Finset F.BottomSite) (V : Set F.Space) (hV : IsOpen V) (hd : d∈V)
    (hCode : ∀ p∈K, ∃ m n w,F.read d p=Q.encode m n w)
    (hDistinct : Set.InjOn (F.read d) K) :
    ∃ y∈V,(z,y)∈U ∧ ∀ p∈K,F.read y p=F.read d p := by
  let em := (Fintype.equivFin (↥K)).symm
  let e : Fin (Fintype.card (↥K))↪F.BottomSite :=
    em.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let split := F.split e
  let payload := (split d).1
  have hEnum (j) : e j∈K := (em j).2
  have hRange (p : F.BottomSite) (hp : p∈K) : ∃ j,e j=p :=
    ⟨em.symm ⟨p,hp⟩,congrArg Subtype.val (em.apply_symm_apply _)⟩
  have hEq (x : F.Space) (j) : (split x).1 j=F.read x (e j) := F.split_read e x j
  have hCode' (j) : ∃ m n w,payload j=Q.encode m n w := by
    obtain ⟨m,n,w,he⟩ := hCode _ (hEnum j)
    exact ⟨m,n,w,(hEq d j).trans he⟩
  choose m n w he using hCode'
  have hp : payload=(fun j=>Q.encode (m j) (n j) (w j)) := funext he
  have hi : Injective (fun j=>Q.encode (m j) (n j) (w j)) := by
    rw [←hp]
    intro j k h
    exact e.injective (hDistinct (hEnum j) (hEnum k) ((hEq d j).symm.trans (h.trans (hEq d k))))
  have hD : Dense {p : F.Tail e | (z,split.symm (payload,p))∈U} := by
    rw [hp]
    exact hQ _ e m n w hi
  let W := {p : F.Tail e | split.symm (payload,p)∈V}
  have hW : IsOpen W := hV.preimage (split.continuous_symm.comp (continuous_const.prodMk continuous_id))
  have hN : W.Nonempty := ⟨(split d).2,by
    change split.symm ((split d).1,(split d).2)∈V
    simpa only [Prod.eta,split.symm_apply_apply] using hd⟩
  obtain ⟨p,hpW,hpU⟩ := hD.inter_open_nonempty W hW hN
  let y := split.symm (payload,p)
  refine ⟨y,hpW,hpU,?_⟩
  intro t ht
  obtain ⟨k,rfl⟩ := hRange t ht
  rw [←hEq y k,←hEq d k]
  change (split (split.symm (payload,p))).1 k=payload k
  rw [split.apply_symm_apply]

structure LocalContinuation {G : Type t} (r : G→F.Space) (W : Set G)
    (Q : PrintedBottomWordCode) (tag : ℕ) where
  centre : F.Space
  frozen : Finset F.BottomSite
  patch : Set F.Space
  patchOpen : IsOpen patch
  centreIn : centre∈patch
  coded : ∀ p∈frozen,∃ m n w,F.read centre p=Q.encode (Nat.pair tag m) n w
  distinct : Set.InjOn (F.read centre) frozen
  advance : ∀ y∈patch,(∀ p∈frozen,F.read y p=F.read centre p)→
    ∀ U,IsOpen U→y∈U→ ∃ g∈W,r g∈U

set_option maxHeartbeats 3000000 in
theorem finite_product_motion_hits
    {I : Type s} [Finite I] (C : I→PhysicalPayloadChart.{u,v})
    (G : I→Type t) [∀ i,TopologicalSpace (G i)] [∀ i,PolishSpace (G i)] [∀ i,Nonempty (G i)]
    (r : ∀ i,G i→(C i).Space) (hr : ∀ i,Continuous (r i))
    (Q : PrintedBottomWordCode) (tag : I↪ℕ)
    (localRule : ∀ i (W : Set (G i)),IsOpen W→W.Nonempty→
      Nonempty ((C i).LocalContinuation (r i) W Q (tag i)))
    (z : Z) (U : ℕ→Set (Z×(product C).Space)) (hU : ∀ n,IsOpen (U n))
    (hQ : ∀ n,(product C).SupportsAt (U n) Q z) :
    ∃ g : ∀ i,G i,∀ n,(z,product_split C (fun i=>r i (g i)))∈U n := by
  let H (g : ∀ i,G i) := product_split C (fun i=>r i (g i))
  have hH : Continuous H := (product_split C).continuous.comp (continuous_pi fun i=>(hr i).comp (continuous_apply i))
  let R (n : ℕ) : Set (∀ i,G i) := {g | (z,H g)∈U n}
  have openR (n : ℕ) : IsOpen (R n) := (hU n).preimage (continuous_const.prodMk hH)
  have denseR (n : ℕ) : Dense (R n) := by
    apply dense_iff_inter_open.mpr
    intro W hW hN
    obtain ⟨g,hg⟩ := hN
    obtain ⟨V,hV,hSub⟩ := isOpen_pi_iff'.mp hW g hg
    let D (i : I) := Classical.choice (localRule i (V i) (hV i).1 ⟨g i,(hV i).2⟩)
    let d : (product C).Space := product_split C (fun i=>(D i).centre)
    let _ : Fintype I := Fintype.ofFinite I
    let K : Finset (product C).BottomSite := Finset.univ.biUnion fun i=>
      (D i).frozen.image (product_bottom C i)
    let V' : Set (product C).Space := (product_split C).symm ⁻¹' univ.pi (fun i=>(D i).patch)
    have hV' : IsOpen V' := (isOpen_set_pi (Set.finite_univ) (fun i _=>(D i).patchOpen)).preimage
      (product_split C).continuous_symm
    have hd : d∈V' := by
      change (product_split C).symm (product_split C (fun i=>(D i).centre)) ∈
        (univ : Set I).pi (fun i=>(D i).patch)
      rw [Homeomorph.symm_apply_apply]
      exact fun i _=>(D i).centreIn
    have hCode (p) (hp : p∈K) : ∃ m n w,(product C).read d p=Q.encode m n w := by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q,r,w,h⟩ := (D i).coded j hj
      exact ⟨Nat.pair (tag i) q,r,w,h⟩
    have hDistinct : InjOn ((product C).read d) K := by
      intro p hp q hq he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
      change (C i).read (D i).centre j=(C l).read (D l).centre k at he
      obtain ⟨a,n,x,ha⟩ := (D i).coded j hj
      obtain ⟨b,m,y,hb⟩ := (D l).coded k hk
      have eq := ha.symm.trans (he.trans hb)
      have e : (Nat.pair (tag i) a,n)=(Nat.pair (tag l) b,m) := by
        by_contra hn
        exact Set.disjoint_left.mp (Q.disjoint_slices _ _ _ _ hn) (mem_range_self x) ⟨y,eq.symm⟩
      have e' : (tag i,a)=(tag l,b) := by
        simpa only [Nat.unpair_pair] using congrArg Nat.unpair (congrArg Prod.fst e)
      have ei := tag.injective (congrArg Prod.fst e')
      subst l
      exact congrArg (product_bottom C i) ((D i).distinct hj hk he)
    obtain ⟨y,hyV,hyU,hKeep⟩ := (product C).hit_frozen_section Q (U n) z (hQ n) d K V' hV' hd hCode hDistinct
    let a := (product_split C).symm y
    let A : Set (∀ i,(C i).Space) := {a | (z,product_split C a)∈U n}
    have hA : IsOpen A := (hU n).preimage (continuous_const.prodMk (product_split C).continuous)
    have ha : a∈A := by
      change (z,product_split C ((product_split C).symm y))∈U n
      rwa [Homeomorph.apply_symm_apply]
    obtain ⟨B,hB,hBA⟩ := isOpen_pi_iff'.mp hA a ha
    have hLocal (i : I) : ∃ t∈V i,r i t∈B i := by
      apply (D i).advance (a i) (hyV i (mem_univ _)) ?_ (B i) (hB i).1 (hB i).2
      intro p hp
      have hm : product_bottom C i p∈K := Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
      have he := hKeep (product_bottom C i p) hm
      rw [←Homeomorph.apply_symm_apply (product_split C) y] at he
      exact he
    choose g hg hB' using hLocal
    exact ⟨g,hSub (fun i _=>hg i),hBA (fun i _=>hB' i)⟩
  obtain ⟨g,hg⟩ := (dense_iInter_of_isOpen openR denseR).nonempty
  exact ⟨g,fun n=>(show g∈R n from mem_iInter.mp hg n)⟩

end PhysicalPayloadChart
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PhysicalPayloadChart.finite_product_motion_hits

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- Freeze the genuine finite graph before testing an open set. The
target of the test may be picked jointly with any other factors before
this local continuation is applied. -/
theorem printedActualCorpus_single_frozen_continuation
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (x : Diagram (printedDiagramSpec S)) (gap : PrintedWidthTwo (L:=L) a) (bottom : Rank a)
    (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
    let z := G.complete.map C
    ∃ V : Set (Diagram (printedDiagramSpec S)), IsClopen V ∧ z∈V ∧
      ∀ y∈V, (∀ r i j, G.graph r i j → ∀ hr : r.1=0,
        printedRawBase S y r hr j=printedRawBase S z r hr j) →
      ∀ U, IsOpen U → y∈U →
      ∃ cert : PrintedSingleCertificate S, cert.packet.1.Contains G ∧ C∈cert.sourceTest ∧
      cert.targetTest⊆U ∧
      (∀ r i j, cert.packet.1.graph r i j → (r.1=0) → G.graph r i j ∨
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
  let z := G.complete.map C
  obtain ⟨N,G₀,h00,h0f,_,_,hRef⟩ := G.freeze_before_refining hG hc gap bottom C
    (printedActualCorpus_raw_paths_injective hc tag E Q A hT x)
  let V := G.frozenTest G₀ N z
  refine ⟨V,G.frozenTest_isClopen G₀ N z hG h0f,G.mem_frozenTest G₀ N z,?_⟩
  intro y hy hBase U hU hyU
  obtain ⟨B,eB,hTest⟩ := printedRawFiniteCylinder_refine y hU hyU
  have hBottom' := hBase
  have hBits := hy.1
  have hPaths := hy.2
  rw [←eB] at hBottom' hBits hPaths
  obtain ⟨K,hKG,hKf,hKr,hKb⟩ := hRef B hBottom' hBits hPaths
  obtain ⟨H,hHK,hHr,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA ((fun O hO hN=>by
        obtain ⟨p,hp⟩ := printedLookupPool_refines_every_open O hO hN
        exact ⟨p,fun m hm n w=>hp (hPool p m n w hm)⟩))
      x B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open K hKr
  obtain ⟨cert,eC,hC,hU'⟩ := B.compile_certificate H (hFin hKf) C hHr
    (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp))
  refine ⟨cert,eC.symm ▸ (h00.trans hKG).trans hHK,hC,hU'.trans hTest,?_⟩
  rw [eC]
  intro r i j h hr
  exact (hSafe r i j h).elim (fun hk=>Or.inl (hKb r i j hk hr)) (fun he=>Or.inr (he hr))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_frozen_continuation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open InvariantsUniversality.PolishPermutation InvariantsUniversality.SmoothDiagramAction
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

def printedSinglePayloadChart {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) : PhysicalPayloadChart.{u+1,0} where
  Site := Rank a×ℕ
  Fibre p := ((printedDiagramSpec S).shape p.1).Entry
  topologies p := inferInstanceAs (TopologicalSpace ((printedDiagramSpec S).shape p.1).Entry)
  polish p := shapeEntryPolish _
  countable := by let _ : Countable (Rank a) := hc; infer_instance
  bottom := {p | p.1.1=0}
  homeo p hp := by
    let e : ((printedDiagramSpec S).shape p.1)=.base hp := shape_at_base _ hp
    exact e.symm ▸ Homeomorph.refl PrintedCantor

theorem printedSinglePayloadChart.read_actual {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (x : Diagram (printedDiagramSpec S)) (p : (printedSinglePayloadChart S hc).BottomSite) :
    (printedSinglePayloadChart S hc).read (printedSingleCurry (printedDiagramSpec S) x) p=
      printedRawBase S x p.1.1 p.2 p.1.2 := by
  have eq (s : Shape p.1.1) (h : s=.base p.2) (d : s.Entry) :
      (Eq.ndrec (a:=Shape.base p.2) (motive:=fun t : Shape p.1.1=>t.Entry ≃ₜ PrintedCantor)
        (Homeomorph.refl PrintedCantor) h.symm) d=Eq.mp (congrArg Shape.Entry h) d := by
    subst s
    rfl
  exact eq _ (shape_at_base _ p.2) _

theorem printedSinglePayloadChart.source_localContinuation
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (label : ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p →
      Q.encode (Nat.pair label m) n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : r.1=0)
    (W : Set (PrintedSingleMatchingCarrier S)) (hW : IsOpen W) (hNE : W.Nonempty) :
    let localQ := PrintedForestDiagramSpec.factorWordCode Q label
    let C := printedConcreteMasterCorpus S hc tag E localQ (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
    Nonempty ((printedSinglePayloadChart S hc).LocalContinuation
      (fun f : PrintedSingleMatchingCarrier S=>
        printedSingleCurry (printedDiagramSpec S) ((subgroupReindexing S f).map C)) W Q label) := by
  let localQ := PrintedForestDiagramSpec.factorWordCode Q label
  let C := printedConcreteMasterCorpus S hc tag E localQ (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
  let F := printedSinglePayloadChart S hc
  let H : Diagram (printedDiagramSpec S) ≃ₜ F.Space := printedSingleCurry (printedDiagramSpec S)
  obtain ⟨f,hf⟩ := hNE
  obtain ⟨I,hI⟩ := printedSingleMatching_open_forward f W hW hf
  obtain ⟨G,hG,hRead⟩ := printedSinglePacket_of_motion (subgroupReindexing S f) I
  let d := G.complete.map C
  let frozen : Finset F.BottomSite := ((G.finite r).toFinset).image fun ij=>
    (⟨(r,ij.2),hr⟩ : F.BottomSite)
  obtain ⟨V,hV,hd,hRef⟩ := printedActualCorpus_single_frozen_continuation hc tag E localQ A hA hPool hT x gap r G hG
  have hw (p : F.BottomSite) :
      F.read (H d) p=printedRawBase S C p.1.1 p.2 ((G.complete.perm p.1.1).symm p.1.2) :=
    (printedSinglePayloadChart.read_actual S hc d p).trans
      (printedRawBase_transport G.complete C p.1.1 p.2 _ _ (Equiv.apply_symm_apply _ _))
  refine ⟨⟨H d,frozen,H.symm ⁻¹' V,hV.2.preimage H.continuous_symm,?_,?_,?_,?_⟩⟩
  · change H.symm (H d)∈V
    rwa [H.symm_apply_apply]
  · intro p _
    rw [hw]
    exact printedActualCorpus_base_is_coded hc tag E localQ A x p.1.1 p.2 _
  · rintro ⟨⟨q,i⟩,hq⟩ _ ⟨⟨q',j⟩,hq'⟩ _ he
    have e : q'=q := Subtype.ext (hq'.trans hq.symm)
    subst q'
    rw [hw,hw] at he
    apply Subtype.ext
    exact congrArg (Prod.mk q) (((G.complete.perm q).symm.injective)
      (printedActualCorpus_raw_base_injective hc tag E localQ A hT x q hq he))
  · intro y hy keep U hU hyU
    have hp (q : Rank a) (i j : ℕ) (h : G.graph q i j) (hq : q.1=0) :
        printedRawBase S (H.symm y) q hq j=printedRawBase S d q hq j := by
      have e : q=r := Subtype.ext (hq.trans hr.symm)
      subst q
      let p : F.BottomSite := ⟨(r,j),hr⟩
      have hm : p∈frozen := Finset.mem_image.mpr ⟨(i,j),(G.finite r).mem_toFinset.mpr h,rfl⟩
      have hp := keep p hm
      have e1 := printedSinglePayloadChart.read_actual S hc (H.symm y) p
      have e2 := printedSinglePayloadChart.read_actual S hc d p
      change F.read (H (H.symm y)) p=_ at e1
      rw [H.apply_symm_apply] at e1
      exact e1.symm.trans (hp.trans e2)
    have inU : H.symm y∈H ⁻¹' U := by
      change H (H.symm y)∈U
      rwa [H.apply_symm_apply]
    obtain ⟨cert,hcG,hSrc,hU',_⟩ := hRef (H.symm y) hy hp (H ⁻¹' U) (hU.preimage H.continuous) inU
    let f' := cert.packet.1.complete.singlePolish
    have hf' : f'∈W := by
      apply hI
      intro q hq
      exact cert.packet.1.complete_matches _ _ _ (hcG _ _ _ (hRead q hq))
    refine ⟨f',hf',?_⟩
    change H ((subgroupReindexing S f').map C)∈U
    rw [RawReindexing.singlePolish_read]
    exact hU' (cert.forces_target C hSrc cert.packet.1.complete cert.packet.1.complete_matches)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSinglePayloadChart.source_localContinuation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

/-- A frozen physical pair may take its next center from a jointly
selected product, then run its own literal chronology. No section
density for a coordinate projection of the joint test is assumed. -/
theorem printedPaired_frozen_continuation
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k x)
    (hDistinct : P.PointOwnersDistinct S k x) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (hTrials : ∀ U : Set (P.ExactPairChart S k),
      ∀ T : PrintedPairedChronologicalBlueprint S P k x B U,T.LiteralTrials) :
    let c₀ := PrintedActualOldPathSeed.temporaryChart (P:=P) (k:=k) (B:=B) (z:=x)
    ∃ (A : Finset (PrintedRawPairSource (a:=a))) (V : Set (P.ExactPairChart S k)),
      IsOpen V ∧ c₀∈V ∧
      ∀ c∈V, ((P.selectedPayloadSplit S k A) c).1=((P.selectedPayloadSplit S k A) c₀).1 →
        ∀ U, IsOpen U → c∈U →
          ∃ H : PrintedFiniteTypedPacket (a:=a), H.1.Includes B ∧ P.testsFromFiniteStage S k x U H.1 := by
  obtain ⟨Z,hPrefixes⟩ := printedActualOldPathSeed_exists_with_prefixes S P k hc gap B hB x hDistinct
  let c₀ := PrintedActualOldPathSeed.temporaryChart (P:=P) (k:=k) (B:=B) (z:=x)
  let V : Set (P.ExactPairChart S k) :=
    {c | ∀ b q,q∈Z.preservedTests b → q.targetHolds (P.exactChartDiagram S k b c)}
  have hV : IsOpen V := by
    have e : V=⋂ b,⋂ q∈({q | q∈Z.preservedTests b} : Set (PrintedRawFiniteRead L S)),
        (P.exactChartDiagram S k b) ⁻¹' {c | q.targetHolds c} := by
      ext c
      simp only [V,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [e]
    exact isOpen_iInter_of_finite fun b=>(List.finite_toSet (Z.preservedTests b)).isOpen_biInter
      fun q _=>q.targetHolds_isClopen.2.preimage (P.exactChartDiagram_continuous S k b)
  have hc₀ : c₀∈V := by
    intro b q hq
    rw [PrintedActualOldPathSeed.temporaryChart_reads gap hz b]
    exact Z.preservedTests_hold b q hq
  refine ⟨Z.frozen.targetRoster,V,hV,hc₀,?_⟩
  intro c hPres hBase U hU hcU
  obtain ⟨W,hW,hU'⟩ := P.chart_finite_target_tests S k c U hU hcU
  have hFix m i n hn := Z.continuation_agrees c hPres m i n hn
  obtain ⟨top,hTop⟩ := PrintedRawFiniteRead.pathDepth_finiteBound W
  obtain ⟨C,hCZ,hCf,hInstall⟩ := Z.installContinuations c hFix top
  let A := Z.frozen.targetRoster ∪ Z.targetTail c top
  obtain ⟨hO,hOne,hP⟩ := Z.activeTarget_closed c top hPrefixes hFix
  obtain ⟨E,R,l,hAR,hWE,hE,hBound,hCov,hBits,hPaths,hRO,hRS,hRP,hN,hMem,hOrder⟩ :=
    printedFiniteFullChronologicalRequest S P k c W hW A hO hOne hP
  have hEtop (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j n v w : ℕ)
      (h : (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b) : n≤top :=
    hBound top hTop b _ h
  obtain ⟨I,hI⟩ := Z.seed_after_continuations hz c hBase hPres E hE C hCf hCZ top hEtop hInstall
  have hIC : I.packet.Includes Z.frozen.C := hI.symm ▸ hCZ
  have hIB : I.packet.Includes B := TypedPairFinitePackets.includes_trans Z.frozen.includes hIC
  have hOld (d : PrintedRawPairSource (a:=a)) (hd : d∈B.realRawAnchors S P k hB) :
      d.motionImage (I.packet.installedReindex P S k)∈A := by
    have hr : d∈B.rawAnchors S P k hB := B.realAnchors_sub_rawAnchors S P k hB hd
    have hf : d∈Z.frozen.roster := Z.frozen.contains (Finset.mem_union_right _ hr)
    have he := congrArg (fun j=>(⟨d.side,d.rank,j⟩ : PrintedRawPairSource))
      (Z.frozen.stable d hf I.packet hIC)
    rw [show d.motionImage (I.packet.installedReindex P S k)=d.motionImage (B.installedReindex P S k) from he]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d,hf,rfl⟩)
  obtain ⟨Q,hQB,hPick,hClean,hFacts⟩ := I.trimClean gap B hIB hB hOld hO hOne hP
  have old : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
      (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b →
        (⟨b,r,j⟩ : PrintedRawPairSource)∈A → (⟨b,(scheduleLadder L r hr n).1,w⟩ : PrintedRawPairSource)∈A := by
    intro b r hr i j n v w h hd
    have hR := Z.activeOld_targetRung_mem c top hPrefixes hFix ⟨b,r,j⟩ hd hr n (hEtop b r hr i j n v w h)
    have he := hE b _ h
    change PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n=w at he
    change (⟨b,(scheduleLadder L r hr n).1,
      PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n⟩
      : PrintedRawPairSource)∈A at hR
    simpa only [he] using hR
  let T : PrintedPairedChronologicalBlueprint S P k x B U :=
    ⟨c,E,A,R,l,Q,hQB,hAR,hE,hCov,hBits,hPaths,old,hRO,hRS,hRP,hO,hOne,hP,hN,hMem,hOrder,
      fun t ht=>hU' t (fun b q hq=>ht b q (hWE b q hq))⟩
  have hOrigins : PrintedRepresentedClassFacts S P k T.initial.packet T.A := by
    constructor
    · intro r hr b u t ht
      exact I.firstClassOrigin_afterTrim Q hPick Z.frozen hIC Finset.subset_union_left hFacts gap r hr b u t ht
    · intro r hr b hb u t ht
      exact I.extraClassOrigin_afterTrim Q hPick Z.frozen hIC Finset.subset_union_left hFacts gap r hr b hb u t ht
  exact T.executeLiteralTrials gap hz (hTrials U T) hClean hOrigins

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPaired_frozen_continuation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
local instance : TopologicalSpace (Equiv.Perm ℕ) := InvariantsUniversality.PolishPermutation.permTopology

def PairWindowSpec.physicalPayloadChart
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    PhysicalPayloadChart.{u+1,0} where
  Site := range (P.occurrenceOwner S k)
  Fibre p := p.1.Fibre
  topologies p := inferInstanceAs (TopologicalSpace p.1.Fibre)
  polish p := p.1.fibrePolish
  countable := by
    let _ : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
    exact (Set.countable_range (P.occurrenceOwner S k)).to_subtype
  bottom := {p | p.1.IsBottom}
  homeo p hp := p.1.bottomHomeo hp

namespace PairWindowSpec
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
variable (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)

theorem read_base_physical (x : Bool→Diagram (printedDiagramSpec S)) (hx : P.PhysicalPairCompatible S k x)
    (b : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ)
    (j : (P.physicalPayloadChart S k).BottomSite)
    (e : j.1=P.chartKey S k (.base b r hr i)) :
    (P.physicalPayloadChart S k).read (P.chartFromCompatible S k x) j
      =occurrenceReadRaw P S k x (.base b r hr i) := by
  cases j with
  | mk j hj =>
    change j=P.chartKey S k (.base b r hr i) at e
    subst j
    exact P.chartFromCompatible_at S k x hx _

theorem source_localContinuation (x : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k x) (hDistinct : P.PointOwnersDistinct S k x)
    (gap : PrintedWidthTwo (L:=L) a)
    (Q : PrintedBottomWordCode) (tag : ℕ)
    (hCode : ∀ b (r : Rank a) (hr : r.1=0) j,∃ m n w,
      occurrenceReadRaw P S k x (.base b r hr j)=Q.encode (Nat.pair tag m) n w)
    (hTrials : ∀ B (U : Set (P.ExactPairChart S k)),
      ∀ T : PrintedPairedChronologicalBlueprint S P k x B U,T.LiteralTrials)
    (W : Set (P.PolishMatchingCarrier S k)) (hW : IsOpen W) (hN : W.Nonempty) :
    Nonempty ((P.physicalPayloadChart S k).LocalContinuation
      (fun g : P.PolishMatchingCarrier S k=>P.chartFromCompatible S k (fun b=>(g.toMotion.side b).map (x b)))
      W Q tag) := by
  obtain ⟨B,hB⟩ := PairWindowSpec.PolishMatchingCarrier.finitePackets_basis (P:=P) (S:=S) (k:=k) gap W hW hN
  obtain ⟨A,V,hV,hc₀,hAdvance⟩ := printedPaired_frozen_continuation S P k x hx hDistinct (inferInstance : Countable (Rank a)) gap B.1 B.2
    (hTrials B.1)
  let M := B.1.installedMotion P S gap k
  let z := fun b=>(M.side b).map (x b)
  let c₀ := PrintedActualOldPathSeed.temporaryChart (P:=P) (k:=k) (B:=B.1) (z:=x)
  have hZ := M.keeps_chart x hx
  have hZP := M.keeps_pointOwnersDistinct x hDistinct
  let F := P.physicalPayloadChart S k
  let D : Set F.BottomSite := Subtype.val ⁻¹' P.selectedPayloadOwners S k A
  have hD : D.Finite := (P.selectedPayloadOwners_finite S k A).preimage Subtype.val_injective.injOn
  let frozen := hD.toFinset
  have hSlot (p : F.BottomSite) (hp : p∈frozen) :
      ∃ (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ),p.1=P.chartKey S k (.base b r hr j) := by
    obtain ⟨d,_,ha,he⟩ := (show p.1∈P.selectedPayloadOwners S k A from hD.mem_toFinset.mp hp)
    exact ⟨d.side,d.rank,ha,d.index,he⟩
  have ht (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ) :
      ∃ m n w,occurrenceReadRaw P S k z (.base b r hr j)=Q.encode (Nat.pair tag m) n w := by
    let i := ((M.side b).perm r).symm j
    have hm : (M.side b).perm r i=j := ((M.side b).perm r).apply_symm_apply j
    have he := printedOccurrenceBase_reindexed S P k M.side x b r hr i
    rw [hm] at he
    obtain ⟨m,n,w,h⟩ := hCode b r hr i
    exact ⟨m,n,w,he.trans h⟩
  refine ⟨⟨c₀,frozen,V,hV,hc₀,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨b,r,hr,j,e⟩ := hSlot p hp
    obtain ⟨m,n,w,h⟩ := ht b r hr j
    exact ⟨m,n,w,(P.read_base_physical S k z hZ b r hr j p e).trans h⟩
  · intro p hp q hq he
    obtain ⟨b,r,hr,j,e⟩ := hSlot p hp
    obtain ⟨s,r',hr',i,e'⟩ := hSlot q hq
    have er : r'=r := Subtype.ext (hr'.trans hr.symm)
    subst r'
    have hv := (P.read_base_physical S k z hZ b r hr j p e).symm.trans
      (he.trans (P.read_base_physical S k z hZ s r hr i q e'))
    let shape := shape_at_base ((printedDiagramSpec S).shape r) hr
    rw [occurrenceReadRaw_base P S k z b r hr j shape,
      occurrenceReadRaw_base P S k z s r hr i shape] at hv
    have eq := (Equiv.cast (congrArg Shape.Entry shape)).injective hv
    have hk : r.1≤k.1 := by rw [hr]; exact zero_le
    have hOwn := hZP r (Or.inl hr) b s (Or.inr hk) j i eq
    apply Subtype.ext
    rw [e,e']
    exact Subtype.ext (congrArg (PrintedPairOwner.base r) hOwn)
  · intro y hy hRead U hU hyU
    have hPayload : ((P.selectedPayloadSplit S k A) y).1=((P.selectedPayloadSplit S k A) c₀).1 := by
      funext p
      obtain ⟨d,hd,hr,he⟩ := p.2
      have hp : p.1.1.IsBottom := by rw [he]; trivial
      let i : F.BottomSite := ⟨p.1,hp⟩
      have hi : i∈frozen := hD.mem_toFinset.mpr p.2
      exact (p.1.1.bottomHomeo hp).injective (hRead i hi)
    obtain ⟨H,hHB,hHit⟩ := hAdvance y hy hPayload U hU hyU
    let f := (H.1.installedMotion P S gap k).toPolish
    refine ⟨f,hB H.1 hHB,?_⟩
    have he := (P.motionEquivPolish S k).left_inv (H.1.installedMotion P S gap k)
    change f.toMotion=H.1.installedMotion P S gap k at he
    change P.chartFromCompatible S k (fun b=>(f.toMotion.side b).map (x b))∈U
    rw [he]
    exact P.installedHit_of_testsFromFiniteStage S k x U H.1 hHit

end PairWindowSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.source_localContinuation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Filter Topology
open scoped Classical
noncomputable section

/-- The physical normalized type does not depend on which genuine
same-parent catalogue pair provides its reference flags. -/
theorem printedPhysicalClassKind_reference_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ p₁ q₁ : ℕ)
    (h₀ : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (h₁ : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁)
    (kind : SplitClassKind) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) kind ↔
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₁ q₁) kind := by
  let C (a b : ℕ) := printedPhysicalClassKey S hc E r s hs hlt p h x y a b
  have transport {p₀ q₀ p₁ q₁ : ℕ}
      (A : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
      (B : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁) :
      PrintedClassesOccur (C p₀ q₀) kind → PrintedClassesOccur (C p₁ q₁) kind := by
    cases kind with
    | twoSided =>
      exact fun _=>printedPhysicalClassKind_twoSided S hc E r s hs hlt p h x y p₁ q₁ B
    | leftOnly =>
      rw [show PrintedClassesOccur (C p₀ q₀) .leftOnly ↔ _ from
        printedPhysicalClassKind_leftOnly_iff S hc E r s hs hlt p h x y p₀ q₀,
        show PrintedClassesOccur (C p₁ q₁) .leftOnly ↔ _ from
        printedPhysicalClassKind_leftOnly_iff S hc E r s hs hlt p h x y p₁ q₁]
      rintro ⟨i,hi,hNo⟩
      obtain ⟨f,_,hf⟩ := printedSharedClass_infinitely_many_same_kind S hc E r s hs hlt p h
        x y i p₀ q₀ p₁ q₁ hi A B
      exact ⟨f 0,(hf 0).1,fun hz=>hNo ((hf 0).2.mpr hz)⟩
    | rightOnly =>
      rw [show PrintedClassesOccur (C p₀ q₀) .rightOnly ↔ _ from
        printedPhysicalClassKind_rightOnly_iff S hc E r s hs hlt p h x y p₀ q₀,
        show PrintedClassesOccur (C p₁ q₁) .rightOnly ↔ _ from
        printedPhysicalClassKind_rightOnly_iff S hc E r s hs hlt p h x y p₁ q₁]
      rintro ⟨i,hi,hNo⟩
      obtain ⟨f,_,hf⟩ := printedSharedClass_right_infinitely_many_same_kind S hc E r s hs hlt p h
        x y i p₀ q₀ p₁ q₁ hi A B
      exact ⟨f 0,(hf 0).1,fun hz=>hNo ((hf 0).2.mpr hz)⟩
  exact ⟨transport h₀ h₁,transport h₁ h₀⟩

theorem PairWindowSpec.eq_of_private_occurs (P Q : PairWindowSpec)
    (hp : P.privatePart=Q.privatePart) (hc : ∀ k,P.occurs k ↔ Q.occurs k) : P=Q := by
  have h : P.occurs=Q.occurs := funext fun k=>propext (hc k)
  cases P
  cases Q
  simp_all

#print axioms printedPhysicalClassKind_reference_iff

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 4700000

/-- This type datum is determined by original inputs and their fixed alphabet,
not by the generic lookup or the bottom dictionary used to realize them. -/
inductive PrintedInputPairType {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (k : Rank a) (x y : Diagram (printedDiagramSpec S)) (P : PairWindowSpec) : Prop where
  | terminal (hTop : ¬k.1+1<a)
      (hPrivate : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)
      (hKind : P.occurs=(·=.twoSided)) : PrintedInputPairType S hc E k x y P
  | successor (t : Rank a) (ht : t.1=k.1+1) (p : Option (ParentSpec t)) (hlt : k.1<t.1)
      (h : (printedDiagramSpec S).shape t=.successor ⟨k,hlt⟩ ht.symm p)
      (q₀ : ℕ) (hRef : PrintedPairedCatalogueParent S hc E t k ht.symm hlt p h x y 0 q₀)
      (hPrivate : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)
      (hKind : P.occurs=PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt p h x y 0 q₀)) :
      PrintedInputPairType S hc E k x y P

theorem PrintedInputPairType.unique {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {hc : Countable (Rank a)}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P Q : PairWindowSpec}
    (hP : PrintedInputPairType S hc E k x y P) (hQ : PrintedInputPairType S hc E k x y Q) :
    P=Q := by
  cases hP with
  | terminal hTop hPrivate hKind =>
    cases hQ with
    | terminal _ hPrivate' hKind' =>
      apply PairWindowSpec.eq_of_private_occurs P Q (hPrivate.trans hPrivate'.symm)
      intro m
      rw [hKind,hKind']
    | successor t ht =>
      exact (hTop (ht ▸ t.2)).elim
  | successor t ht p hlt h q₀ hRef hPrivate hKind =>
    cases hQ with
    | terminal hTop =>
      exact (hTop (ht ▸ t.2)).elim
    | successor t' ht' p' hlt' h' q₁ hRef' hPrivate' hKind' =>
      have he : t'=t := Subtype.ext (ht'.trans ht.symm)
      subst t'
      have h1 : parentSpec ((printedDiagramSpec S).shape t)=p := by rw [h]; rfl
      have h2 : parentSpec ((printedDiagramSpec S).shape t)=p' := by rw [h']; rfl
      have ep : p'=p := h2.symm.trans h1
      clear h1 h2
      subst p'
      refine PairWindowSpec.eq_of_private_occurs P Q (hPrivate.trans hPrivate'.symm) ?_
      intro m
      rw [hKind,hKind']
      exact printedPhysicalClassKind_reference_iff S hc E t k ht.symm hlt p h x y 0 q₀ 0 q₁ hRef hRef' m

theorem printedConcreteCorpus_pair_typed_at_terminal_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (hTop : ∀ r : Rank a,r.1≤k.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F ∧
        PrintedInputPairType S hc E k x y P := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,
    printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff,
    (·=.twoSided),rfl⟩
  let Local := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b :=
    fun r par=>if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local par).slots b)
    else printedLocalEnumeration_default S P k b r par
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ := by
    refine printedSortFromLocalEnumeration_fixes_before S P k b (R b) ?_ r hr
    intro q hq
    funext p
    simp [R,show q≠k from fun he=> (ne_of_lt hq) (congrArg Subtype.val he)]
  let F : Bool→RawReindexing D
    | false => B false
    | true => N.after (B true)
  let z := fun b=>(F b).map (if b then C y else C x)
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) :=
    RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [hFixed false q hq]; rfl)
      (fun q hq i=>by rw [hFixed true q hq]; rfl) q hq i
  have row (r : Rank a) (i j : ℕ)
      (hEq : P.vertexOwner S k r false i=P.vertexOwner S k r true j) : z false r i=z true r j := by
    obtain ⟨u,rfl⟩ := ((F false).perm r).surjective i
    obtain ⟨v,rfl⟩ := ((F true).perm r).surjective j
    apply matchedRawSlots_same_entry_after_sorted_prefix L hc (C x) (C y) k r (hTop r) M
      (F false) (F true) hTogether u v
    by_cases hr : r.1<k.1
    · have hIdx : (F false).perm r u=(F true).perm r v :=
        PrintedVertexOwner.prefix.inj (by simpa [PairWindowSpec.vertexOwner,hr] using hEq)
      exact (M.matchesValue r hr u v).mpr (((F true).perm r).injective (hIdx.symm.trans (hTogether r hr u)))
    · have hR : r=k := Subtype.ext (le_antisymm (hTop r) (le_of_not_gt hr))
      subst r
      obtain ⟨hp,hd⟩ := (P.vertexOwner_atSplit_cross S k _ _).mp hEq
      let w := N.perm k v
      have hLeft := printedSort_preserves_local_window_parent S P k false (B false) (hFixed false) gap k
        (by exact le_add_right (le_refl _)) u
      have hRight := printedSort_preserves_local_window_parent S P k true (B true) (hFixed true) gap k
        (by exact le_add_right (le_refl _)) w
      have hPar : (scheduleNode S k).parentSlot u=(scheduleNode S k).parentSlot w :=
        hLeft.symm.trans (hp.trans hRight)
      let par := (scheduleNode S k).parentSlot u
      let d := (Local par).slots false |>.symm ⟨u,rfl⟩
      let e := (Local par).slots true |>.symm ⟨w,hPar.symm⟩
      have hRLocal (b : Bool) (p₀ : (scheduleNode S k).physicalParent) :
          R b k p₀ = (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b) := by
        simp [R]
      have oldDigit (b : Bool) (i : ℕ) (pa : (scheduleNode S k).physicalParent)
          (ha : (scheduleNode S k).parentSlot i=pa) :
          P.splitDigitRaw S k b ((B b).perm k i)=((Local pa).slots b).symm ⟨i,ha⟩ := by
        subst pa
        unfold PairWindowSpec.splitDigitRaw B
        rw [printedSortFromLocalEnumeration_reads S P k b _ k i,hRLocal b]
        let cast : (P.childAt k k b).Digit ≃
            SplitChildDigit (printedPhysicalSplitPrivate D x y k b) :=
          Equiv.cast (congrArg PairChildSpec.Digit (hChild b))
        let crt := (Local ((scheduleNode S k).parentSlot i)).slots b
        change cast ((cast.trans crt).symm ⟨i,rfl⟩)=crt.symm ⟨i,rfl⟩
        exact cast.apply_symm_apply _
      have hl : P.splitDigitRaw S k false ((F false).perm k u)=d := oldDigit false u par rfl
      have hr : P.splitDigitRaw S k true ((F true).perm k v)=e := oldDigit true w par hPar.symm
      rw [hl,hr] at hd
      have truth := ((Local par).key_iff d e).mpr hd
      change vertexEq D (C x) (C y) k _ ((N.perm k).symm _) at truth
      simpa [d,e,w] using truth
  have hRLocal (b : Bool) (p₀ : (scheduleNode S k).physicalParent) :
      R b k p₀ = (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b) := by
    simp [R]
  have hSame (r : Rank a) (hr : r.1<k.1) : z false r=z true r := by
    funext i
    exact row r i i (by simp [PairWindowSpec.vertexOwner,hr])
  have hGeneric (b : Bool) : z b ∈ printedGenericDiagrams D := by
    cases b with
    | false =>
      exact (F false).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x)
    | true =>
      exact (F true).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y)
  have hPoint := P.pointOwnersDistinct_of_aligned_split S k z hGeneric hSame
    (printedPhysicalSplitSort_point_owner S hc tag E Q T k x y N P.distinct P.occurs P.twoSided Local R hRLocal hSame)
  have hComp : P.PhysicalPairCompatible S k z := by
    apply P.physicalPairCompatible_of_sorted_aliases S k z
    · intro r b c i j he
      cases b <;> cases c
      · obtain rfl := P.vertexOwner_injectiveOnSide S k r false he
        rfl
      · exact row r i j he
      · exact (row r j i he.symm).symm
      · obtain rfl := P.vertexOwner_injectiveOnSide S k r true he
        rfl
    · intro r hr
      exact False.elim ((not_lt_of_ge (hTop r)) (hr.symm ▸ lt_add_one k.1))
    · intro r q hr hq heq
      exact False.elim ((not_lt_of_ge (hTop q)) (hq.symm ▸ lt_add_one k.1))
  have endRank : ¬k.1+1<a := fun he=>
    (not_lt_of_ge (hTop ⟨k.1+1,he⟩)) (lt_add_one k.1)
  refine ⟨P,F,⟨⟨rfl,hComp,hPoint,⟨M,hTogether⟩,?_,?_,?_⟩,.terminal endRank rfl rfl⟩⟩
  · exact printedPhysicalSplitSort_owners_iff_sameParent S hc tag E Q T gap k x y N
      P.distinct P.occurs P.twoSided Local R (fun b q hq=>by
        funext p
        change R b q p=printedLocalEnumeration_default S P k b q p
        simp [R,show q≠k from fun he=>ne_of_lt hq (congrArg Subtype.val he)]) hRLocal
  · dsimp only
    intro r hr
    exact False.elim ((not_lt_of_ge (hTop r)) (hr.symm ▸ lt_add_one k.1))
  · dsimp only
    intro r hr
    have he : k.1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc]; exact (lt_add_one _).trans (lt_add_one _)
    exact False.elim ((not_lt_of_ge (hTop r)) he)

set_option maxHeartbeats 4500000 in
theorem printedConcreteCorpus_pair_typed_with_successor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k t : Rank a) (ht : t.1=k.1+1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F ∧
        PrintedInputPairType S hc E k x y P := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  obtain ⟨p,hlt,h⟩ := shape_at_successor ht.symm (D.shape t)
  have hParentEarlier (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<k.1 := by
    have hp : parentSpec (D.shape t)=some q := by rw [h,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent t] at hp
    exact printedParent_below_window S gap k t (windowFirst_le_second k t ht) q hp
  obtain ⟨q₀,hRef⟩ := printedFirstClass_reference_parent_pair S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M
  let occurs := PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt p h x y 0 q₀)
  have hTwo : occurs .twoSided := printedPhysicalClassKind_twoSided S hc E t k ht.symm hlt p h x y 0 q₀ hRef
  have hDistinct := printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDistinct,occurs,hTwo⟩
  let Split := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  let First (par : (scheduleNode S t).physicalParent) :=
    printedPhysicalFirstLocal_exact S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M N hN par 0 q₀ hRef
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  have hNext (r : Rank a) (hr : r.1=k.1+2) : t.1+1=r.1 := by
    rw [ht,hr,add_assoc,one_add_one_eq_two]
  let shape (r : Rank a) (hr : r.1=k.1+2) := shape_at_successor (hNext r hr) (D.shape r)
  let NextParent (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose
  let NextLt (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose
  let NextShape (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose_spec
  let Extra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :=
    printedPhysicalExtraLocal_from_palette S hc tag E Q T gap k t r ht hr hlt (NextLt r hr) (hNext r hr)
      p (NextParent r hr) h (NextShape r hr) x y 0 q₀ hRef P rfl rfl M N hN b hb par
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b := fun r par=>
    if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b)
    else if e : r=t then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b)
    else if e : r.1=k.1+2 ∧ P.extra b=true then
      (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r e.1 b e.2))).trans
        ((Extra r e.1 b e.2 par).slots)
    else printedLocalEnumeration_default S P k b r par
  have hRt : k.1<t.1 := by rw [ht]; exact lt_add_one _
  have hTK : t≠k := fun he=>ne_of_gt hRt (congrArg Subtype.val he)
  have hDefault (b : Bool) (r : Rank a) (hr : r.1<k.1) : R b r=printedLocalEnumeration_default S P k b r := by
    funext par
    have hNo : r.1≠k.1+2 := ne_of_lt (hr.trans (by
      have ht' : t.1<k.1+2 := by rw [ht,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
      exact hRt.trans ht'))
    simp [R,show r≠k from fun he=>ne_of_lt hr (congrArg Subtype.val he),
      show r≠t from fun he=>ne_of_lt (hr.trans hRt) (congrArg Subtype.val he),hNo]
  have hSplit (b : Bool) (par : (scheduleNode S k).physicalParent) :
      R b k par=(Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b) := by
    simp [R]
  have hFirst (b : Bool) (par : (scheduleNode S t).physicalParent) :
      R b t par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b) := by
    simp [R,hTK]
  have hExtra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :
      R b r par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))).trans
        ((Extra r hr b hb par).slots) := by
    have hp : t.1<r.1 := by rw [←hNext r hr]; exact lt_add_one _
    have hrk : r≠k := fun he=>ne_of_gt (hRt.trans hp) (congrArg Subtype.val he)
    have hrt : r≠t := fun he=>ne_of_gt hp (congrArg Subtype.val he)
    simp [R,hrk,hrt,hr,hb]
  let F := printedCorpusSortPair S P k N R
  let z := fun (b : Bool)=>(F b).map (if b then C y else C x)
  obtain ⟨hRows,hSemantic⟩ := printedPhysicalSplitSort_rows_and_values S hc tag E Q T gap k x y M N hN
    hDistinct occurs hTwo Split R hDefault hSplit
  have hKey := printedPhysicalFirstSort_owner_values S hc E k t ht hlt p h x y gap N hDistinct occurs hTwo
    First R hDefault hFirst
  have hCross (u v : ℕ) (hL : P.vertexOwner S k k false u=P.vertexOwner S k k true v) :
      vertexEq D (C x) (C y) k ((F false).perm k |>.symm u) ((F true).perm k |>.symm v) := by
    apply hSemantic
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hSame (r : Rank a) (hr : r.1<k.1) : z false r=z true r := by
    funext i
    exact hRows r false true i i (by simp [PairWindowSpec.vertexOwner,hr])
  have hGeneric (b : Bool) : z b ∈ printedGenericDiagrams D := by
    cases b with
    | false =>
      exact (F false).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x)
    | true =>
      exact (F true).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y)
  have hPoint := P.pointOwnersDistinct_of_aligned_split S k z hGeneric hSame
    (printedPhysicalSplitSort_point_owner S hc tag E Q T k x y N hDistinct occurs hTwo Split R hSplit hSame)
  have hComp : P.PhysicalPairCompatible S k z := by
    apply P.physicalPairCompatible_of_sorted_aliases S k z hRows
    · intro r hr b c i j u v hu hv hC hL
      have he : r=t := Subtype.ext (hr.trans ht.symm)
      subst r
      exact printedSortedFirstClassAlias S hc tag E Q T hT P k t ht hlt p h x y hP F hCross hKey b c i j u v hu hv hC hL
    · intro r q hr hq heq b i j u v hb hTwoU hTwoV hC hL
      have hqt : q=t := Subtype.ext (hq.trans ht.symm)
      subst q
      have hK := printedPhysicalExtraSort_owner_values S hc E k r t hr (hNext r hr) (NextLt r hr)
        (NextParent r hr) (NextShape r hr) (if b then y else x) gap N P
        (printedSideNextShared D t k ht.symm hlt p h x y b) b hb (Extra r hr b hb) R hDefault (hExtra r hr b hb)
      exact printedSortedExtraClassAlias S hc tag E Q T P k t r ht hr hlt (NextLt r hr) (hNext r hr)
        p (NextParent r hr) h (NextShape r hr) x y rfl F hKey b i j u v hb hTwoU hL (hK i j) hC
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) := by
    let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
    exact RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [printedSortFromLocalEnumeration_fixes_before S P k false
        (R false) (hDefault false) q hq]; rfl)
      (fun q hq i=>by rw [printedSortFromLocalEnumeration_fixes_before S P k true
        (R true) (hDefault true) q hq]; rfl) q hq i
  refine ⟨P,F,⟨⟨rfl,hComp,hPoint,⟨M,hTogether⟩,?_,?_,?_⟩,
    .successor t ht p hlt h q₀ hRef rfl rfl⟩⟩
  · exact printedPhysicalSplitSort_owners_iff_sameParent S hc tag E Q T gap k x y N
      hDistinct occurs hTwo Split R hDefault hSplit
  · dsimp only
    intro r hr
    have he : r=t := Subtype.ext (hr.trans ht.symm)
    subst r
    exact ⟨p,hlt,h,printedPhysicalFirstSort_owner_iff_sameParent S hc E k t ht hlt p h x y gap N
      hDistinct occurs hTwo First R hDefault hFirst⟩
  · dsimp only
    intro r hr b hb
    exact ⟨t,ht,hlt,p,h,hNext r hr,NextLt r hr,NextParent r hr,NextShape r hr,
      printedPhysicalExtraSort_owner_iff_sameParent S hc E k r t hr (hNext r hr) (NextLt r hr)
        (NextParent r hr) (NextShape r hr) (if b then y else x) gap N P
        (printedSideNextShared D t k ht.symm hlt p h x y b) b hb (Extra r hr b hb) R hDefault (hExtra r hr b hb)⟩

theorem printedConcreteCorpus_pair_typed_at_any_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F ∧
        PrintedInputPairType S hc E k x y P := by
  by_cases hNext : k.1+1<a
  · exact printedConcreteCorpus_pair_typed_with_successor S hc tag E Q T hT gap k
      ⟨k.1+1,hNext⟩ rfl x y hP hDiff
  · have hTop (r : Rank a) : r.1≤k.1 := by
      by_contra hh
      have hr := lt_of_not_ge hh
      have hLe : k.1+1≤r.1 := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt hr
      exact hNext (hLe.trans_lt r.2)
    exact printedConcreteCorpus_pair_typed_at_terminal_split S hc tag E Q T hT gap k hTop x y hP hDiff

#print axioms PrintedInputPairType.unique
#print axioms printedConcreteCorpus_pair_typed_at_any_split

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

/-- Extract the actual typed pairing and all six local finite role
reservoirs before imposing any open requirement. -/
theorem printedTypedCorpus_prepared
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a)
    (tag : Rank a↪ℕ) (alphabet : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (A : List ℕ→Bool)
    (hPool : ∀ p m n w,m∈printedLookupCylinderPartition p→Q.encode m n w∈printedLookupPool p)
    (hLookup : ∀ i p k,PrintedTrialLegal p→∃ n∈printedLookupCylinderPartition i,k≤n ∧
      ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (hTrace : ∀ r l (w w' : PrintedRestrictionCode),w≠w'→∃ n,A (printedLookupKey tag r (n::l) w)≠
      A (printedLookupKey tag r (n::l) w'))
    (k : Rank a) (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r l w=>A (printedLookupKey tag r l w))
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing (printedDiagramSpec S),
      let X := fun b : Bool=>(F b).map (C (if b then y else x))
      PrintedInputPairType S hc alphabet k x y P ∧ P.PhysicalPairCompatible S k X ∧
      P.PointOwnersDistinct S k X ∧
      ∀ (B : TypedPairFinitePackets a) (U : Set (P.ExactPairChart S k))
        (P₀ : PrintedPairedChronologicalBlueprint S P k X B U),P₀.LiteralTrials := by
  let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r l w=>A (printedLookupKey tag r l w))
  let score := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  have trace : ∀ r l (B B' : PrintedRestrictionCode),B≠B'→∃ n,score r (n::l) B≠score r (n::l) B' := hTrace
  let parts := printedLookupCylinderPartition
  obtain ⟨P,F,R,hType⟩ := printedConcreteCorpus_pair_typed_at_any_split S hc tag alphabet Q score trace gap k x y hP hDiff
  let X := fun b : Bool=>(F b).map (C (if b then y else x))
  let z := fun b : Bool=>(F b).map (if b then C y else C x)
  have eX : X=z := by funext b;cases b <;> rfl
  have hX : P.PhysicalPairCompatible S k X := eX.symm ▸ R.compatible
  have hPoints : P.PointOwnersDistinct S k X := eX.symm ▸ R.points
  have hP₀ : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word := by
    intro word
    obtain ⟨j,hj⟩ := printedLookupPool_refines_every_open _ (printedFiniteWordCylinder_open word)
      (printedFiniteWordCylinder_nonempty word)
    exact ⟨j,fun m hm n z=>hj (hPool j m n z hm)⟩
  have primitive : SharedSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X :=
    R.normalized_sharedSplit_finite_trial gap hTrace hP parts hLookup hP₀
  have hOrd {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralOrdinaryTrials := by
    apply R.normalized_ordinaryTrials_of_split gap hP hTrace parts hLookup hP₀ P₀
    · intro _ C J _ hj hE _
      exact P₀.sharedSplit_provides_scores gap hX primitive C J hj hE
    · intro _ C b j m hm _ _
      exact R.normalized_privateSplit_provides_scores hTrace hP parts hLookup hP₀ P₀ C b j m hm
  have hFresh {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralFreshClassTrials := by
    let FRESH (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralFreshClassTrials
    have H : FRESH z := fun C=>R.literalFreshClassTrials parts A hLookup hTrace gap hP C
    exact (Eq.mpr (congrArg FRESH eX) H) P₀
  have hExisting {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralExistingClassTrials := by
    let EXIST (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralExistingClassTrials
    have H : EXIST z := R.literalExistingClassTrials parts A hLookup hTrace gap hP B V
    exact (Eq.mpr (congrArg EXIST eX) H) P₀
  exact ⟨P,F,hType,hX,hPoints,fun _ _ P₀=>⟨hOrd P₀,hFresh P₀,hExisting P₀⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedTypedCorpus_prepared

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open InvariantsUniversality.PolishPermutation InvariantsUniversality.SmoothDiagramAction
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

abbrev ViewType (F : PrintedForestDiagramSpec.{u,v} M) (m : M) :=
  Option (Rank (F.height m)×PairWindowSpec)

def viewChart (F : PrintedForestDiagramSpec.{u,v} M) (m : M) :
    F.ViewType m→PhysicalPayloadChart.{u+1,0}
  | none => printedSinglePayloadChart (F.schedule m) (F.count m)
  | some (k,P) => @PairWindowSpec.physicalPayloadChart (F.ladder m) (F.height m) (F.count m) P (F.schedule m) k

def viewRead (F : PrintedForestDiagramSpec.{u,v} M) (m : M) :
    ∀ p : F.ViewType m,(F.viewChart m p).Space→Bool→Diagram (F.diagram m)
  | none => fun d _ => (printedSingleCurry (F.diagram m)).symm d
  | some (k,P) => fun d b=>P.exactChartDiagram (F.schedule m) k b d

theorem viewRead_continuous (F : PrintedForestDiagramSpec.{u,v} M) (m : M) (p : F.ViewType m) (b : Bool) :
    Continuous (fun d=>(F.viewRead m p) d b) := by
  cases p with
  | none => exact (printedSingleCurry (F.diagram m)).continuous_symm
  | some r =>
    obtain ⟨k,P⟩ := r
    exact P.exactChartDiagram_continuous (F.schedule m) k b

namespace CorpusCoding
variable (C : F.CorpusCoding)

def Fits (m : M) (x y : F.Space) : F.ViewType m→Prop
  | none => Interval.Prefix (F.diagram m) (F.height m) (x m) (y m)
  | some (k,P) => Interval.Prefix (F.diagram m) k.1 (x m) (y m) ∧
      ¬rosterEq (F.diagram m) (x m) (y m) k ∧
      PrintedInputPairType (F.schedule m) (F.count m) (C.alphabet m) k (x m) (y m) P

structure PreparedFactor (Q : PrintedBottomWordCode)
    (m : M) (x y : F.Space) (p : F.ViewType m) where
  Motion : Type (u+1)
  topology : TopologicalSpace Motion
  polish : @PolishSpace Motion topology
  inhabited : Nonempty Motion
  reads : Motion→(F.viewChart m p).Space
  continuous : @Continuous Motion _ topology inferInstance reads
  continuation : ∀ W : Set Motion, @IsOpen Motion topology W → W.Nonempty →
    Nonempty ((F.viewChart m p).LocalContinuation reads W Q (C.labels m))
  preserves : ∀ (f : Motion) b,
    Interval.Prefix (F.diagram m) (F.height m) ((C.source Q (if b then y else x)) m)
      (F.viewRead m p (reads f) b)

theorem prepare_factor (Q : PrintedBottomWordCode)
    (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (m : M) (gap : PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x y : F.Space) (p : F.ViewType m) (hp : C.Fits m x y p) :
    Nonempty (C.PreparedFactor Q m x y p) := by
  let _ : Countable (Rank (F.height m)) := F.count m
  let S := F.schedule m
  let D := F.diagram m
  let c := C.source Q
  let r := F.bottom m
  let Q' := C.wordCode Q m
  have hpo := C.wordCode_pool Q hPool m
  cases p with
  | none =>
    let E := printedSingleCurry D
    let G := PrintedSingleMatchingCarrier S
    let rd (f : G) := E ((subgroupReindexing S f).map (c x m))
    have hN : Nonempty G := ⟨(printedIdReindexing D).singlePolish⟩
    refine ⟨⟨G,inferInstance,parentSubgroup_polish D,hN,rd,?_,?_,?_⟩⟩
    · exact E.continuous.comp (printedSingleMatching_continuous_map (c x m))
    · exact printedSinglePayloadChart.source_localContinuation S (F.count m) gap (C.tag m)
        (C.alphabet m) Q (C.labels m) (C.truth m) (C.legal m) hpo (C.distinguishes m) (x m) r rfl
    · intro f b
      have rel := prefixEquivalence (F.ladder m) (F.count m) D (F.height m)
      have hR := (subgroupReindexing S f).prefixRelated (c x m) (F.height m)
      have hFin : F.viewRead m none (rd f) b=(subgroupReindexing S f).map (c x m) :=
        E.symm_apply_apply _
      rw [hFin]
      cases b with
      | false => exact hR
      | true =>
        exact rel.trans (rel.symm (((C.source_generic_prefix Q x y m).2 _).mpr hp)) hR
  | some q =>
    rcases q with ⟨k,P⟩
    obtain ⟨P',N,hType,hCompat,hPoints,hTrials⟩ := printedTypedCorpus_prepared S (F.count m) gap
      (C.tag m) (C.alphabet m) Q' (C.truth m) hpo (C.legal m) (C.distinguishes m)
      k (x m) (y m) hp.1 hp.2.1
    have e : P'=P := hType.unique hp.2.2
    subst P'
    let raw (b : Bool) := c (if b then y else x) m
    let X : Bool→Diagram D := fun b=>(N b).map (raw b)
    have hrd (b : Bool) : (if b then y else x) m=(if b then y m else x m) := by cases b <;> rfl
    have eX : X=fun b=>(N b).map (printedConcreteMasterCorpus S (F.count m) (C.tag m)
      (C.alphabet m) Q' (C.table m) (if b then y m else x m)) := by
      funext b
      exact congrArg (fun z=>(N b).map (printedConcreteMasterCorpus S (F.count m) (C.tag m)
        (C.alphabet m) Q' (C.table m) z)) (hrd b)
    let G := P.PolishMatchingCarrier S k
    let rd (f : G) := P.chartFromCompatible S k (fun b=>(f.toMotion.side b).map (X b))
    let e : FiniteIndexMatching := ⟨∅,by simp,by simp⟩
    let empty : TypedPairFinitePackets (F.height m) :=
      ⟨fun _ _=>e,fun _=>e,fun _ _=>e,fun _ _=>e,fun _ _ _ _=>e,
        fun _ _=>e,fun _ _ _=>e,fun _ _ _=>e⟩
    let hN : Nonempty G := ⟨(empty.installedMotion P S gap k).toPolish⟩
    have hX : P.PhysicalPairCompatible S k X := eX.symm ▸ hCompat
    refine ⟨⟨G,inferInstance,P.polishMatchingCarrier_polish S k,hN,rd,?_,?_,?_⟩⟩
    · exact PairWindowSpec.PolishMatchingCarrier.continuous_chart X
    · apply P.source_localContinuation S k X hX (eX.symm ▸ hPoints) gap Q (C.labels m) ?_ (eX.symm ▸ hTrials)
      intro b q hq j
      let i := ((N b).perm q).symm j
      let h := shape_at_base (D.shape q) hq
      have hBase : occurrenceReadRaw P S k X (.base b q hq j)=printedRawBase S (X b) q hq j := by
        rw [occurrenceReadRaw_base P S k X b q hq j h]
        rfl
      have hTransport := printedRawBase_transport (N b) (raw b) q hq i j (Equiv.apply_symm_apply _ _)
      obtain ⟨n,t,w,he⟩ := printedActualCorpus_base_is_coded (F.count m) (C.tag m) (C.alphabet m)
        Q' (C.truth m) ((if b then y else x) m) q hq i
      exact ⟨n,t,w,hBase.trans (hTransport.trans he)⟩
    · intro f b
      have hAfter := f.toMotion.keeps_chart X hX
      have he := P.chartFromCompatible_reads S k _ hAfter b
      change Interval.Prefix D (F.height m) (raw b) (P.exactChartDiagram S k b (rd f))
      rw [show P.exactChartDiagram S k b (rd f)=(f.toMotion.side b).map (X b) from he]
      let rel := prefixEquivalence (F.ladder m) (F.count m) D (F.height m)
      exact rel.trans ((N b).prefixRelated (raw b) _) ((f.toMotion.side b).prefixRelated (X b) _)

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.prepare_factor

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

def viewProduct {I : Type s} [Countable I] (idx : I→M)
    (p : ∀ i,F.ViewType (idx i)) :=
  PhysicalPayloadChart.product (fun i=>F.viewChart (idx i) (p i))

def viewProductRead {I : Type s} [Countable I] (idx : I→M)
    (p : ∀ i,F.ViewType (idx i)) (d : (F.viewProduct idx p).Space)
    (i : I) (b : Bool) : Diagram (F.diagram (idx i)) :=
  F.viewRead (idx i) (p i)
    ((PhysicalPayloadChart.product_split (fun i=> F.viewChart (idx i) (p i))).symm d i) b

theorem viewProductRead_continuous {I : Type s} [Countable I] (idx : I→M)
    (p : ∀ i,F.ViewType (idx i)) (i : I) (b : Bool) :
    Continuous (fun d=>F.viewProductRead idx p d i b) :=
  (F.viewRead_continuous (idx i) (p i) b).comp ((continuous_apply i).comp
    (PhysicalPayloadChart.product_split (fun i=>F.viewChart (idx i) (p i))).continuous_symm)

namespace CorpusCoding

variable (C : F.CorpusCoding)
variable {Z : Type w} [TopologicalSpace Z]
set_option maxHeartbeats 2900000 in
/-- Match one arbitrary finite subforest by mixed single and paired
native motions, using the same payload dictionary as the unary copy. -/
theorem actual_product_comparison_hit {I : Type s} [Finite I] (idx : I↪M)
    (Q : PrintedBottomWordCode)
    (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x y : F.Space) (p : ∀ i,F.ViewType (idx i)) (hp : ∀ i,C.Fits (idx i) x y (p i))
    (z : Z) (U : ℕ→Set (Z×(F.viewProduct idx p).Space)) (hU : ∀ n,IsOpen (U n))
    (hQ : ∀ n,(F.viewProduct idx p).SupportsAt (U n) Q z) :
    ∃ d : (F.viewProduct idx p).Space,(∀ n,(z,d)∈U n) ∧
      ∀ i b, Interval.Prefix (F.diagram (idx i)) (F.height (idx i))
        (C.source Q (if b then y else x) (idx i)) (F.viewProductRead idx p d i b) := by
  let A (i : I) := F.viewChart (idx i) (p i)
  let prep (i : I) := Classical.choice (C.prepare_factor Q hPool (idx i) (gap (idx i)) x y (p i) (hp i))
  let G (i : I) := (prep i).Motion
  let _ (i : I) : TopologicalSpace (G i) := (prep i).topology
  let _ (i : I) : PolishSpace (G i) := (prep i).polish
  let _ (i : I) : Nonempty (G i) := (prep i).inhabited
  let r (i : I) : G i→(A i).Space := (prep i).reads
  obtain ⟨g,hg⟩ := PhysicalPayloadChart.finite_product_motion_hits A G r
    (fun i=>(prep i).continuous) Q (idx.trans C.labels) (fun i W hW hN=>(prep i).continuation W hW hN)
    z U hU hQ
  let d := PhysicalPayloadChart.product_split A (fun i=>r i (g i))
  refine ⟨d,hg,?_⟩
  intro i b
  have e : F.viewProductRead idx p d i b=F.viewRead (idx i) (p i) (r i (g i)) b :=
    congrArg (fun a : ∀ i,(A i).Space=>F.viewRead (idx i) (p i) (a i) b)
      ((PhysicalPayloadChart.product_split A).symm_apply_apply _)
  rw [e]
  exact (prep i).preserves (g i) b

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_product_comparison_hit

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
local instance : TopologicalSpace (Equiv.Perm ℕ) := InvariantsUniversality.PolishPermutation.permTopology

def PrintedTypedPairedCorpusMatching {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : Prop :=
  ∀ (tests : PrintedOrdinalPairTests S I) (tag : Rank a↪ℕ)
      (alphabet : PrintedAlphabetEnumerators (printedDiagramSpec S))
      (Q : PrintedBottomWordCode) (B : List ℕ→Bool),
    (∀ p m n w,m∈printedLookupCylinderPartition p→Q.encode m n w∈printedLookupPool p)→
    ((tests.asFamily).payloadRequest hc).Supports Q→
    (∀ i p k,PrintedTrialLegal p→∃ n∈printedLookupCylinderPartition i,k≤n ∧
      ∀ t∈p,B (printedTrialEval n t.1)=t.2)→
    (∀ r l (w w' : PrintedRestrictionCode),w≠w'→∃ n,B (printedLookupKey tag r (n::l) w)≠
      B (printedLookupKey tag r (n::l) w'))→
    let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r l w=>B (printedLookupKey tag r l w))
    ∀ i k x y, Prefix (printedDiagramSpec S) k.1 x y→
      ¬ rosterEq (printedDiagramSpec S) x y k→
      ∃ (P : PairWindowSpec) (F : Bool→RawReindexing (printedDiagramSpec S))
          (d : P.ExactPairChart S k) (e : Bool→RawReindexing (printedDiagramSpec S)),
        PrintedInputPairType S hc alphabet k x y P ∧
        P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x)) ∧
        (∀ n,d∈tests.test i k P n) ∧
        ∀ b,P.exactChartDiagram S k b d=(e b).map ((F b).map (if b then C y else C x))


/-- The same corpus chosen to perform the simultaneous unary tests also
has all its exact paired portions movable into the prescribed binary tests.
No new corpus or payload dictionary is chosen for a pair. -/
theorem printedTypedPairedCorpusMatching_of_widthTwo {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] (gap : PrintedWidthTwo (L:=L) a) :
    PrintedTypedPairedCorpusMatching S hc (I:=I) := by
  intro tests tag alphabet Q A hPool hQ hLookup hTrace C i k x y hP hDiff
  let score := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  have trace : ∀ r l (B B' : PrintedRestrictionCode),B≠B'→∃ n,score r (n::l) B≠score r (n::l) B' := hTrace
  let parts := printedLookupCylinderPartition
  obtain ⟨P,F,R,hType⟩ := printedConcreteCorpus_pair_typed_at_any_split S hc tag alphabet Q score trace gap k x y hP hDiff
  let X := fun b : Bool=>(F b).map (C (if b then y else x))
  let z := fun b : Bool=>(F b).map (if b then C y else C x)
  let U := tests.test i k P
  have eX : X=z := by funext b;cases b <;> rfl
  have hX : P.PhysicalPairCompatible S k X := eX.symm ▸ R.compatible
  have hPoints : P.PointOwnersDistinct S k X := eX.symm ▸ R.points
  have hOpen : ∀ n,IsOpen (U n) := tests.testOpen i k P
  have hP₀ : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word := by
    intro word
    obtain ⟨j,hj⟩ := printedLookupPool_refines_every_open _ (printedFiniteWordCylinder_open word)
      (printedFiniteWordCylinder_nonempty word)
    exact ⟨j,fun m hm n z=>hj (hPool j m n z hm)⟩
  have hSections (n : ℕ) (B : PrintedFiniteTypedPacket (a:=a))
      (A : Finset (PrintedRawPairSource (a:=a))) :
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A)
          (PrintedActualOldPathSeed.temporaryChart (B:=B.1) (z:=X))).1,q)) ⁻¹' U n) :=
    (tests.asFamily).concreteCorpus_temporaryPayloadSection hc tag alphabet Q score hQ
      (i,k,P,n) (fun b=>if b then y else x) F gap B.1 hX hPoints A
  have primitive : SharedSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X :=
    R.normalized_sharedSplit_finite_trial gap hTrace hP parts hLookup hP₀
  have hOrd {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralOrdinaryTrials := by
    apply R.normalized_ordinaryTrials_of_split gap hP hTrace parts hLookup hP₀ P₀
    · intro _ C J _ hj hE _
      exact P₀.sharedSplit_provides_scores gap hX primitive C J hj hE
    · intro _ C b j m hm _ _
      exact R.normalized_privateSplit_provides_scores hTrace hP parts hLookup hP₀ P₀ C b j m hm
  have hFresh {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralFreshClassTrials := by
    let FRESH (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralFreshClassTrials
    have H : FRESH z := fun C=>R.literalFreshClassTrials parts A hLookup hTrace gap hP C
    exact (Eq.mpr (congrArg FRESH eX) H) P₀
  have hExisting {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralExistingClassTrials := by
    let EXIST (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralExistingClassTrials
    have H : EXIST z := R.literalExistingClassTrials parts A hLookup hTrace gap hP B V
    exact (Eq.mpr (congrArg EXIST eX) H) P₀
  have H : PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) X U :=
    ⟨hX,hPoints,hSections,fun _ _ P₀=>⟨hOrd P₀,hFresh P₀,hExisting P₀⟩⟩
  obtain ⟨G,hD,_,hMeet⟩ := H.denseGdelta hc gap hOpen (⋂ n,U n) Subset.rfl
  let e : FiniteIndexMatching := ⟨∅,by simp,by simp⟩
  let empty : TypedPairFinitePackets a :=
    ⟨fun _ _=>e,fun _=>e,fun _ _=>e,fun _ _=>e,fun _ _ _ _=>e,
      fun _ _=>e,fun _ _ _=>e,fun _ _ _=>e⟩
  let _ : Nonempty (P.PolishMatchingCarrier S k) := ⟨(empty.installedMotion P S gap k).toPolish⟩
  obtain ⟨f,hf⟩ := hD.nonempty
  obtain ⟨d,hReads,hd⟩ := hMeet f hf
  exact ⟨P,F,d,fun b=>f.toMotion.side b,hType,R.compatible,mem_iInter.mp hd,
    fun b=>(hReads b).trans (congrArg (f.toMotion.side b).map (congrFun eX b))⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedTypedPairedCorpusMatching_of_widthTwo

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

def printedLocalizedPairTests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (P : PairWindowSpec)
    (O : ℕ→Set (P.ExactPairChart S k))
    (hOpen : ∀ n, IsOpen (O n)) (hDense : ∀ n, Dense (O n)) :
    PrintedOrdinalPairTests S Unit where
  test := fun _ r Q n => if hr : r=k then if hQ : Q=P then (hr.symm ▸ hQ.symm ▸ O n) else univ else univ
  testOpen := by
    intro _ r Q n
    by_cases hr : r=k
    · subst r
      by_cases hQ : Q=P
      · subst Q
        simpa using hOpen n
      · simp [hQ]
    · simp [hr]
  testDense := by
    intro _ r Q n
    by_cases hr : r=k
    · subst r
      by_cases hQ : Q=P
      · subst Q
        simpa using hDense n
      · simp [hQ]
    · simp [hr]

/-- A typed comparison and either of its endpoints can independently test
their actual residual charts without asserting any open projection to
the unconstrained single-diagram space. -/
theorem printedTypedPair_single_joint_residual {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (k : Rank a) (x y : Diagram (printedDiagramSpec S)) (P : PairWindowSpec)
    (hPre : Prefix (printedDiagramSpec S) k.1 x y)
    (hDiff : ¬rosterEq (printedDiagramSpec S) x y k)
    (hType : PrintedInputPairType S hc E k x y P) (b : Bool)
    (pair : ℕ→Set (P.ExactPairChart S k))
    (hOpen : ∀ n, IsOpen (pair n)) (hDense : ∀ n, Dense (pair n))
    (single : PrintedSingleOpenFamily S) :
    ∃ (d : P.ExactPairChart S k) (w : Diagram (printedDiagramSpec S)),
      (∀ n, d∈pair n) ∧ (∀ n, w∈single.test n) ∧
        Prefix (printedDiagramSpec S) a w (P.exactChartDiagram S k b d) := by
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  let tests := printedLocalizedPairTests S k P pair hOpen hDense
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Rank a)
  let tag : Rank a↪ℕ := ⟨f,hf⟩
  obtain ⟨Q,A,hPool,hS,hQ,hA,hT⟩ :=
    printedActualCorpus_joint_preparations S hc tag single tests.asFamily
  let T := fun r l B=>A (printedLookupKey tag r l B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨Q',F,d,e,hType',_,hd,he⟩ :=
    printedTypedPairedCorpusMatching_of_widthTwo S hc gap tests tag E Q A hPool hQ hA hT
      () k x y hPre hDiff
  have eq : Q'=P := hType'.unique hType
  subst Q'
  have hNonempty : (univ : Set (Diagram D)).Nonempty := ⟨x,mem_univ _⟩
  obtain ⟨R,_,_,_,hRead⟩ := printedActualCorpus_parameterized_single_enumeration hc tag E Q A
    hA hPool hT single hS gap univ isOpen_univ hNonempty
  let p : Diagram D×PrintedCantor := (if b then y else x,fun _=>false)
  refine ⟨d,(R p).map (C p.1),?_,(hRead p).2,?_⟩
  · intro n
    simpa [tests,printedLocalizedPairTests] using hd n
  · rw [he b]
    change Prefix D a ((R p).map (C p.1)) ((e b).map ((F b).map (if b then C y else C x)))
    have hcase : (if b then C y else C x)=C p.1 := by cases b <;> rfl
    rw [hcase]
    let rel := prefixEquivalence L hc D a
    exact rel.trans (rel.symm ((R p).prefixRelated (C p.1) a))
      (rel.trans ((F b).prefixRelated (C p.1) a)
        ((e b).prefixRelated ((F b).map (C p.1)) a))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedTypedPair_single_joint_residual
