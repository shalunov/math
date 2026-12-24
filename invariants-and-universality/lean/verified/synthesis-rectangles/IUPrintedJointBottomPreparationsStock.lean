import IUPrintedCorpusAllSplitChartsStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedFiniteProjection_dense_preimage {I : Type v} {J : Type w} [Finite J]
    (e : J↪I) {U : Set (J→PrintedCantor)} (hU : Dense U) :
    Dense ((fun x : I→PrintedCantor=>fun j=>x (e j)) ⁻¹' U) := by
  apply dense_iff_inter_open.mpr
  intro V hV hNV
  obtain ⟨x,hx⟩ := hNV
  obtain ⟨F,O,hO,hF⟩ := isOpen_pi_iff.mp hV x hx
  let W (j : J) := if e j∈F then O (e j) else univ
  have hW (j : J) : IsOpen (W j) ∧ x (e j)∈W j := by
    by_cases h : e j∈F
    · simpa [W,h] using hO _ h
    · simp [W,h]
  have hWO : IsOpen ((univ : Set J).pi W) :=
    isOpen_set_pi Set.finite_univ (fun j _=>(hW j).1)
  have hWN : ((univ : Set J).pi W).Nonempty := ⟨fun j=>x (e j),fun j _=>(hW j).2⟩
  obtain ⟨y,hy,hy'⟩ := hU.inter_open_nonempty _ hWO hWN
  let completed (i:I) := if h : i∈range e then y h.choose else x i
  have hComp (j : J) : completed (e j)=y j := by
    have h : e j∈range e := mem_range_self _
    unfold completed
    rw [dite_eq_left h]
    exact congrArg y (e.injective h.choose_spec)
  refine ⟨completed,hF (fun i hi=>?_),?_⟩
  · by_cases h : i∈range e
    · obtain ⟨j,rfl⟩ := h
      rw [hComp]
      exact (ite_eq_left hi : W j=O (e j)) ▸ hy j (mem_univ _)
    · rw [show completed i=x i from dite_eq_right h]
      exact (hO i hi).2
  · have he : (fun j=>completed (e j))=y := funext hComp
    change (fun j=>completed (e j))∈U
    rw [he]
    exact hy'

theorem printedCantor_finiteDigits_refine (x : PrintedCantor) (O : Set PrintedCantor)
    (ho : IsOpen O) (hx : x∈O) :
    ∃ ℓ : ℕ, ∀ y : PrintedCantor, (∀ j<ℓ, y j=x j) → y∈O := by
  obtain ⟨F,V,hV,hF⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨F.sup id+1,fun y hy=>hF (fun i hi=>?_ )⟩
  have h : i < F.sup id+1 := Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)
  exact (hy i h).symm ▸ (hV i hi).2

theorem printedCantor_ne_in_open (x : PrintedCantor) (O : Set PrintedCantor)
    (ho : IsOpen O) (hx : x∈O) : ∃ y∈O,y≠x := by
  obtain ⟨ℓ,hℓ⟩ := printedCantor_finiteDigits_refine x O ho hx
  let y : PrintedCantor := Function.update x ℓ (!x ℓ)
  have hy : y∈O := hℓ y (fun i hi=>Function.update_of_ne (ne_of_lt hi) _ _)
  exact ⟨y,hy,fun h=>by
    have hh := congrFun h ℓ
    rw [show y ℓ=(!x ℓ) from Function.update_self _ _ _] at hh
    exact (Bool.not_eq_self (x ℓ)).mp hh⟩

theorem printedCantor_tuple_neq_dense {I : Type v} {i j : I} (he : i≠j) :
    Dense {x : I→PrintedCantor | x i≠x j} := by
  apply dense_iff_inter_open.mpr
  intro U ho hu
  obtain ⟨x,hx⟩ := hu
  by_cases hh : x i=x j
  · obtain ⟨F,V,hV,hF⟩ := isOpen_pi_iff.mp ho x hx
    let O := if i∈F then V i else univ
    have hO : IsOpen O ∧ x i∈O := by
      by_cases ht : i∈F
      · simpa [O,ht] using hV i ht
      · simp [O,ht]
    obtain ⟨y,hy,hy'⟩ := printedCantor_ne_in_open (x i) O hO.1 hO.2
    let z := Function.update x i y
    refine ⟨z,hF (fun k hk=>?_ ),?_⟩
    · by_cases h : k=i
      · subst k
        have hy' : y∈V i := by
          change y∈(if i∈F then V i else univ) at hy
          have hh' : i∈F := hk
          rwa [ite_eq_left hh'] at hy
        simpa [z] using hy'
      · simpa [z,Function.update_of_ne h] using (hV k hk).2
    · change z i≠z j
      rw [show z i=y from Function.update_self _ _ _,
          show z j=x j from Function.update_of_ne (Ne.symm he) _ _,←hh]
      exact hy'
  · exact ⟨x,hx,hh⟩

def printedCantorPrefix (x : PrintedCantor) (n : ℕ) : Set PrintedCantor :=
  {y | ∀ j<n, y j=x j}

theorem printedCantorPrefix_isClopen (x : PrintedCantor) (n : ℕ) :
    IsClopen (printedCantorPrefix x n) := by
  have he : printedCantorPrefix x n=⋂ j : Fin n, (fun y : PrintedCantor=>y j.1) ⁻¹' {x j.1} := by
    ext y
    simp only [printedCantorPrefix,mem_ofPred_eq,mem_iInter,mem_preimage,mem_singleton_iff]
    exact ⟨fun h j=>h j.1 j.2,fun h j hj=>h ⟨j,hj⟩⟩
  rw [he]
  exact isClopen_iInter_of_finite (fun j=>(isClopen_discrete _).preimage (continuous_apply j.1))

set_option maxHeartbeats 2500000 in
/-- One simultaneous finite-word fusion step. Active leaves may start
inside unrelated prescribed cylinders. The same longer length
protects every injective tuple test and makes all leaves disjoint. -/
theorem printedWordBank_exact_finite_stage {I : Type v} [Finite I]
    {J : Type w} [Finite J] (arity : J→ℕ)
    (test : ∀ j, Set (Fin (arity j)→PrintedCantor))
    (hTest : ∀ j, IsOpen (test j) ∧ Dense (test j))
    (O : I→Set PrintedCantor) (hO : ∀ i, IsOpen (O i) ∧ (O i).Nonempty) (N : ℕ) :
    ∃ m≥N, ∃ c : I→PrintedCantor,
      (∀ i,printedCantorPrefix (c i) m⊆O i) ∧
      (∀ i j, i≠j → Disjoint (printedCantorPrefix (c i) m) (printedCantorPrefix (c j) m)) ∧
      ∀ (y : I→PrintedCantor), (∀ i,y i∈printedCantorPrefix (c i) m) →
        ∀ j (e : Fin (arity j)↪I),(fun v=>y (e v))∈test j := by
  let A := Σ j, Fin (arity j)↪I
  let B := {p : I×I // p.1≠p.2}
  let s : A⊕B → Set (I→PrintedCantor) := Sum.elim
    (fun p=>(fun y : I→PrintedCantor=>fun v=>y (p.2 v)) ⁻¹' test p.1)
    (fun p=>{x | x p.1.1≠x p.1.2})
  have hS (u : A⊕B) : IsOpen (s u) ∧ Dense (s u) := by
    cases u with
    | inl p =>
      exact ⟨(hTest p.1).1.preimage (continuous_pi fun v=>continuous_apply (p.2 v)),
        printedFiniteProjection_dense_preimage p.2 (hTest p.1).2⟩
    | inr p =>
      exact ⟨isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2),printedCantor_tuple_neq_dense p.2⟩
  have hBool : PolishSpace Bool := by
    let f : Bool→ℕ := fun x=>if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hi : Injective f := by
      intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hi).polishSpace
  have hp : PolishSpace PrintedCantor := inferInstanceAs (PolishSpace (ℕ→Bool))
  let _ : Countable I := inferInstance
  let _ : PolishSpace (I→PrintedCantor) := inferInstance
  let _ : Finite A := inferInstance
  let _ : Finite B := inferInstance
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Finite (A⊕B) := inferInstance
  have hDense : Dense (⋂ a,s a) := dense_iInter_of_isOpen (fun u=>(hS u).1) (fun u=>(hS u).2)
  let openBox := (univ : Set I).pi O
  have hOpenBox : IsOpen openBox := isOpen_set_pi Set.finite_univ (fun i _=>(hO i).1)
  have hN : openBox.Nonempty := pi_nonempty_iff.mpr (fun i => ⟨(hO i).2.choose,fun _=>(hO i).2.choose_spec⟩)
  obtain ⟨c,hc,hC⟩ := hDense.inter_open_nonempty openBox hOpenBox hN
  let ok := openBox ∩ ⋂ a,s a
  have hOk : IsOpen ok := hOpenBox.inter (isOpen_iInter_of_finite (fun u=>(hS u).1))
  obtain ⟨F,V,hV,hClose⟩ := isOpen_pi_iff.mp hOk c ⟨hc,hC⟩
  have hRef (i : I) : ∃ m : ℕ, ∀ w∈printedCantorPrefix (c i) m, i∈F → w∈V i := by
    by_cases hi : i∈F
    · obtain ⟨m,hm⟩ := printedCantor_finiteDigits_refine (c i) (V i) (hV i hi).1 (hV i hi).2
      exact ⟨m,fun w hw _=>hm w hw⟩
    · exact ⟨0,fun _ _ hi'=>False.elim (hi hi')⟩
  choose m hm using hRef
  let M := max N ((F.image m).sup id)
  have passed (y : I→PrintedCantor) (hy : ∀ i,y i∈printedCantorPrefix (c i) M) : y∈ok := by
    apply hClose
    intro i hi
    have leM : m i≤M := (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hi)).trans (le_max_right _ _)
    exact hm i (y i) (fun j hj=>hy i j (hj.trans_le leM)) hi
  have center (i : I) : c i∈printedCantorPrefix (c i) M := fun _ _=>rfl
  refine ⟨M,le_max_left _ _,c,?_,?_,?_⟩
  · intro i w hw
    let y := Function.update c i w
    have hy (j : I) : y j∈printedCantorPrefix (c j) M := by
      by_cases h : j=i
      · subst j
        rw [show y i=w from Function.update_self _ _ _]
        exact hw
      · rw [show y j=c j from Function.update_of_ne h _ _]
        exact center j
    have e := (passed y hy).1 i (mem_univ _)
    rwa [show y i=w from Function.update_self _ _ _] at e
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro w hwi hwj
    let y := Function.update (Function.update c i w) j w
    have hI : y i=w := by simp [y,Function.update_of_ne hij]
    have hJ : y j=w := Function.update_self _ _ _
    have hy (k : I) : y k∈printedCantorPrefix (c k) M := by
      by_cases he : k=j
      · subst k; exact hJ.symm ▸ hwj
      · by_cases hb : k=i
        · subst k; exact hI.symm ▸ hwi
        · rw [show y k=c k by simp [y,Function.update_of_ne he,Function.update_of_ne hb]]
          exact center k
    have e := mem_iInter.mp (passed y hy).2 (Sum.inr (⟨(i,j),hij⟩ : B))
    exact e (hI.trans hJ.symm)
  · intro y hy j e
    exact mem_iInter.mp (passed y hy).2 (Sum.inl (⟨j,e⟩ : A))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedWordBank_exact_finite_stage

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

abbrev PrintedWordBankLeaf (n : ℕ) := Fin (n+1) × (Fin n→Bool)

def printedWordBankInputLeaf (n m : ℕ) (h : m≤n) (x : PrintedCantor) : PrintedWordBankLeaf n :=
  (⟨m,Nat.lt_succ_of_le h⟩,fun j=>x j.1)

def printedWordBankLeafParent (n : ℕ) (q : PrintedWordBankLeaf (n+1)) (h : q.1.1<n+1) :
    PrintedWordBankLeaf n :=
  (⟨q.1.1,h⟩,fun j=>q.2 ⟨j.1,j.2.trans (Nat.lt_succ_self _)⟩)

structure PrintedWordBankStage (arity : ℕ→ℕ)
    (U : ∀ j, Set (Fin (arity j)→PrintedCantor))
    (O : ℕ→Set PrintedCantor) (n : ℕ) where
  depth : ℕ
  long : n+1≤depth
  center : PrintedWordBankLeaf n→PrintedCantor
  inside : ∀ q,printedCantorPrefix (center q) depth⊆O q.1.1
  distinct : ∀ q q',q≠q' →
    Disjoint (printedCantorPrefix (center q) depth) (printedCantorPrefix (center q') depth)
  good : ∀ y : PrintedWordBankLeaf n→PrintedCantor,
    (∀ q,y q∈printedCantorPrefix (center q) depth) →
    ∀ (j : Fin (n+1)) (e : Fin (arity j.1)↪PrintedWordBankLeaf n),
      (fun v=>y (e v))∈U j.1

def PrintedWordBankStage.cell {arity U O n} (A : PrintedWordBankStage arity U O n)
    (q : PrintedWordBankLeaf n) : Set PrintedCantor :=
  printedCantorPrefix (A.center q) A.depth

theorem PrintedWordBankStage.center_mem {arity U O n}
    (A : PrintedWordBankStage arity U O n) (q : PrintedWordBankLeaf n) : A.center q∈A.cell q :=
  fun _ _=>rfl

def PrintedWordBankStage.Extends {arity U O n}
    (A : PrintedWordBankStage arity U O n) (B : PrintedWordBankStage arity U O (n+1)) : Prop :=
  ∀ q : PrintedWordBankLeaf (n+1), ∀ h : q.1.1<n+1,
    B.cell q⊆A.cell (printedWordBankLeafParent n q h)

structure PrintedWordBankPlan where
  arity : ℕ→ℕ
  test : ∀ j, Set (Fin (arity j)→PrintedCantor)
  htest : ∀ j,IsOpen (test j) ∧ Dense (test j)
  pool : ℕ→Set PrintedCantor
  hpool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty

theorem PrintedWordBankPlan.first (D : PrintedWordBankPlan) :
    Nonempty (PrintedWordBankStage D.arity D.test D.pool 0) := by
  obtain ⟨m,hm,c,hC,hD,hU⟩ := printedWordBank_exact_finite_stage (I:=PrintedWordBankLeaf 0)
    (J:=Fin 1) (fun j=>D.arity j.1) (fun j=>D.test j.1) (fun j=>D.htest j.1)
      (fun q=>D.pool q.1.1) (fun q=>D.hpool q.1.1) 1
  exact ⟨⟨m,hm,c,hC,hD,hU⟩⟩

theorem PrintedWordBankPlan.next_exists (D : PrintedWordBankPlan) (n : ℕ)
    (A : PrintedWordBankStage D.arity D.test D.pool n) :
    ∃ B : PrintedWordBankStage D.arity D.test D.pool (n+1), A.Extends B := by
  let O (q : PrintedWordBankLeaf (n+1)) :=
    if h : q.1.1<n+1 then A.cell (printedWordBankLeafParent n q h) else D.pool q.1.1
  have hO (q : PrintedWordBankLeaf (n+1)) : IsOpen (O q) ∧ (O q).Nonempty := by
    by_cases h : q.1.1<n+1
    · rw [show O q=A.cell (printedWordBankLeafParent n q h) from dite_eq_left h]
      exact ⟨(printedCantorPrefix_isClopen _ _).2,⟨_,A.center_mem _⟩⟩
    · rw [show O q=D.pool q.1.1 from dite_eq_right h]
      exact D.hpool _
  obtain ⟨m,hm,c,hC,hD,hU⟩ := printedWordBank_exact_finite_stage (I:=PrintedWordBankLeaf (n+1))
    (J:=Fin (n+2)) (fun j=>D.arity j.1) (fun j=>D.test j.1) (fun j=>D.htest j.1) O hO (n+2)
  refine ⟨⟨m,hm,c,?_,hD,hU⟩,?_⟩
  · intro q
    by_cases h : q.1.1<n+1
    · apply (hC q).trans
      rw [show O q=A.cell (printedWordBankLeafParent n q h) from dite_eq_left h]
      exact A.inside (printedWordBankLeafParent n q h)
    · have e : O q=D.pool q.1.1 := dite_eq_right h
      exact e ▸ hC q
  · intro q h
    have e : O q=A.cell (printedWordBankLeafParent n q h) := dite_eq_left h
    exact e ▸ hC q

def PrintedWordBankPlan.stage (D : PrintedWordBankPlan) (n : ℕ) :
    PrintedWordBankStage D.arity D.test D.pool n :=
  match n with
  | 0 => Classical.choice D.first
  | n+1 => (D.next_exists n (D.stage n)).choose

theorem PrintedWordBankPlan.stage_extends (D : PrintedWordBankPlan) (n : ℕ) :
    (D.stage n).Extends (D.stage (n+1)) := (D.next_exists n (D.stage n)).choose_spec

theorem PrintedWordBankPlan.branch_inclusion (D : PrintedWordBankPlan) (m n N : ℕ) (x : PrintedCantor)
    (hm : m≤n) (hn : n≤N) :
    (D.stage N).cell (printedWordBankInputLeaf N m (hm.trans hn) x) ⊆
      (D.stage n).cell (printedWordBankInputLeaf n m hm x) := by
  induction N,hn using Nat.le_induction with
  | base => exact fun _ hz=>hz
  | succ N hn ih =>
    apply Subset.trans ((D.stage_extends N) (printedWordBankInputLeaf (N+1) m
      (hm.trans (hn.trans (Nat.le_succ _))) x) (Nat.lt_succ_of_le (hm.trans hn)))
    exact ih

def PrintedWordBankPlan.code (D : PrintedWordBankPlan) (m : ℕ) (x : PrintedCantor) : PrintedCantor :=
  fun j=> (D.stage (max m j)).center
    (printedWordBankInputLeaf (max m j) m (le_max_left ..) x) j

theorem PrintedWordBankPlan.code_mem_branch (D : PrintedWordBankPlan) (m n : ℕ)
    (x : PrintedCantor) (hm : m≤n) :
    D.code m x∈(D.stage n).cell (printedWordBankInputLeaf n m hm x) := by
  intro j hj
  let N := max m j
  let q := printedWordBankInputLeaf n m hm x
  let q' := printedWordBankInputLeaf N m (le_max_left ..) x
  change (D.stage N).center q' j=(D.stage n).center q j
  by_cases hh : n≤N
  · exact (D.branch_inclusion m n N x hm hh ((D.stage N).center_mem q')) j hj
  · have hn : N≤n := (lt_of_not_ge hh).le
    have hl : j<(D.stage N).depth := (Nat.lt_succ_of_le (le_max_right m j)).trans_le (D.stage N).long
    exact ((D.branch_inclusion m N n x (le_max_left ..) hn ((D.stage n).center_mem q)) j hl).symm

theorem PrintedWordBankPlan.code_inside (D : PrintedWordBankPlan) (m : ℕ) (x : PrintedCantor) :
    D.code m x∈D.pool m :=
  (D.stage m).inside _ (D.code_mem_branch m m x le_rfl)

theorem PrintedWordBankPlan.code_continuous (D : PrintedWordBankPlan) (m : ℕ) : Continuous (D.code m) := by
  apply continuous_pi
  intro j
  let N := max m j
  let f := fun u : Fin N→Bool => (D.stage N).center (⟨m,Nat.lt_succ_of_le (le_max_left ..)⟩,u) j
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp (continuous_pi (fun v=>continuous_apply v.1))

theorem PrintedWordBankPlan.code_injective (D : PrintedWordBankPlan) :
    Injective (fun u : ℕ×PrintedCantor => D.code u.1 u.2) := by
  intro u v he
  change D.code u.1 u.2=D.code v.1 v.2 at he
  by_contra hn
  have hDiff :
      ∃ N, ∀ n≥N, ∀ hu : u.1≤n, ∀ hv : v.1≤n,
        printedWordBankInputLeaf n u.1 hu u.2≠printedWordBankInputLeaf n v.1 hv v.2 := by
    by_cases h : u.1=v.1
    · obtain ⟨j,hj⟩ : ∃ j,u.2 j≠v.2 j := by
        by_contra hp
        exact hn (Prod.ext h (funext (fun j=>by by_contra e;exact hp ⟨j,e⟩)))
      refine ⟨j+1,fun n hN hu hv e=>hj ?_⟩
      exact congrFun (Prod.mk.inj e).2 ⟨j,Nat.lt_of_succ_le hN⟩
    · exact ⟨0,fun _ _ _ _ e=>h (congrArg (fun q : PrintedWordBankLeaf _=>q.1.1) e)⟩
  obtain ⟨N,hN⟩ := hDiff
  let n := max N (max u.1 v.1)
  have hu : u.1≤n := (le_max_left _ _).trans (le_max_right _ _)
  have hv : v.1≤n := (le_max_right _ _).trans (le_max_right _ _)
  have hd := (D.stage n).distinct _ _ (hN n (le_max_left _ _) hu hv)
  exact Set.disjoint_left.mp hd (D.code_mem_branch u.1 n u.2 hu)
    (he.symm ▸ D.code_mem_branch v.1 n v.2 hv)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedWordBankPlan.code_mem_branch
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedWordBankPlan.code_injective

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 2300000 in
theorem PrintedWordBankPlan.code_passes_all_distinct (D : PrintedWordBankPlan)
    (j : ℕ) (z : Fin (D.arity j)→ℕ×PrintedCantor) (hz : Injective z) :
    (fun u => D.code (z u).1 (z u).2)∈D.test j := by
  let I := Fin (D.arity j)
  have hM : ∀ᶠ n : ℕ in atTop, ∀ q : I,(z q).1≤n := by
    apply Filter.eventually_all.mpr
    intro q
    exact eventually_ge_atTop _
  have hDist : ∀ᶠ n : ℕ in atTop, ∀ q v : I, ∀ (hq : (z q).1≤n) (hv : (z v).1≤n), q≠v →
      printedWordBankInputLeaf n (z q).1 hq (z q).2≠printedWordBankInputLeaf n (z v).1 hv (z v).2 := by
    refine Filter.eventually_all.mpr (fun q=>Filter.eventually_all.mpr (fun v=>?_))
    by_cases h : q=v
    · exact Filter.Eventually.of_forall (fun _ _ _ he=>False.elim (he h))
    have zd : z q≠z v := fun e=>h (hz e)
    by_cases hF : (z q).1=(z v).1
    · obtain ⟨i,hi⟩ : ∃ i,(z q).2 i≠(z v).2 i := by
        by_contra H
        exact zd (Prod.ext hF (funext (fun i=>by by_contra e;exact H ⟨i,e⟩)))
      exact (eventually_gt_atTop i).mono (fun n hn _ _ _ he=>hi (congrFun (Prod.mk.inj he).2 ⟨i,hn⟩))
    · exact Filter.Eventually.of_forall (fun _ _ _ _ e=> hF (congrArg (fun p : PrintedWordBankLeaf _=>p.1.1) e))
  obtain ⟨n,hm,hi,hj⟩ := (hM.and (hDist.and (eventually_ge_atTop j))).exists
  let e : I↪PrintedWordBankLeaf n := ⟨fun q=>printedWordBankInputLeaf n (z q).1 (hm q) (z q).2,
    fun q v he=>by by_contra h;exact hi q v (hm q) (hm v) h he⟩
  let w := fun q : I=>D.code (z q).1 (z q).2
  let y (p : PrintedWordBankLeaf n) := if h : p∈range e then w h.choose else (D.stage n).center p
  have hExt (q : I) : y (e q)=w q := by
    let h : e q∈range e := mem_range_self q
    rw [show y (e q)=w h.choose from dite_eq_left h]
    exact congrArg w (e.injective h.choose_spec)
  have hY (p : PrintedWordBankLeaf n) : y p∈(D.stage n).cell p := by
    by_cases hp : p∈range e
    · obtain ⟨q,rfl⟩ := hp
      rw [hExt]
      exact D.code_mem_branch (z q).1 n (z q).2 (hm q)
    · rw [show y p=(D.stage n).center p from dite_eq_right hp]
      exact (D.stage n).center_mem p
  have hTest := (D.stage n).good y hY (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)) e
  have hX : (fun v=>y (e v))=w := funext hExt
  rwa [hX] at hTest

/-- The printed finite-word bank, with arbitrary prescribed open
pools and every countable list of dense open finite tuple tests.
Its application uses the concrete bottom word coding. -/
theorem PrintedWordBankPlan.bottom_word_code (D : PrintedWordBankPlan) :
    ∃ Q : PrintedBottomWordCode,
      (∀ m n p,Q.encode m n p∈D.pool m) ∧
      ∀ j (m n : Fin (D.arity j)→ℕ)
        (w : ∀ q, Fin (n q)→PrintedCantor),
        Injective (fun q => (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))) →
        (fun q=>Q.encode (m q) (n q) (w q))∈D.test j := by
  refine ⟨printedBottomCodeFromBank D.code D.code_injective D.code_continuous, ?_, ?_⟩
  · exact fun _ _ _=>D.code_inside _ _
  · intro j m n w h
    exact D.code_passes_all_distinct j _ h

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedWordBankPlan.code_passes_all_distinct
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedWordBankPlan.bottom_word_code

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

def printedSectionOpenTest {X : Type v} {Y : Type w} (U : Set (X×Y)) (V : Set Y) : Set X :=
  Prod.fst '' (U ∩ (univ ×ˢ V))

theorem printedSectionOpenTest_dense_open {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X×Y)} (hU : IsOpen U) (hD : Dense U) {V : Set Y} (hV : IsOpen V) (hN : V.Nonempty) :
    IsOpen (printedSectionOpenTest U V) ∧ Dense (printedSectionOpenTest U V) := by
  refine ⟨isOpenMap_fst _ (hU.inter (isOpen_univ.prod hV)),dense_iff_inter_open.mpr ?_⟩
  intro T hT hTN
  obtain ⟨z,hz,hz'⟩ := hD.inter_open_nonempty (T ×ˢ V) (hT.prod hV) (hTN.prod hN)
  exact ⟨z.1,hz.1,⟨z,⟨hz',mem_univ _,hz.2⟩,rfl⟩⟩

theorem printedGoodSection_of_basis {X : Type v} {Y : Type w} [TopologicalSpace Y] [SecondCountableTopology Y]
    (U : Set (X×Y)) {x : X} (hx : ∀ V∈countableBasis Y,x∈printedSectionOpenTest U V) :
    Dense {y | (x,y)∈U} := by
  apply dense_iff_inter_open.mpr
  intro V hV
  rintro ⟨y,hy⟩
  obtain ⟨V',hV',hy',hSub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hV
  obtain ⟨⟨z,z'⟩,hz,he⟩ := hx V' hV'
  change z=x at he
  subst z
  exact ⟨z',hSub hz.2.2,hz.1⟩

theorem printedGoodSection_isOpen {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X×Y)} (hU : IsOpen U) (x : X) : IsOpen {y | (x,y)∈U} :=
  hU.preimage (continuous_const.prodMk continuous_id)

structure PrintedGoodPayloadRequests where
  index : Type u
  countable : Countable index
  arity : index→ℕ
  Tail : index→Type v
  topologies : ∀ i, TopologicalSpace (Tail i)
  second : ∀ i, @SecondCountableTopology (Tail i) (topologies i)
  good : ∀ i, Set ((Fin (arity i)→PrintedCantor)×Tail i)
  hOpen : ∀ i, @IsOpen ((Fin (arity i)→PrintedCantor)×Tail i)
    (@instTopologicalSpaceProd _ _ inferInstance (topologies i)) (good i)
  hDense : ∀ i, @Dense ((Fin (arity i)→PrintedCantor)×Tail i)
    (@instTopologicalSpaceProd _ _ inferInstance (topologies i)) (good i)

set_option maxHeartbeats 2700000 in
theorem PrintedGoodPayloadRequests.one_bottom_code (D : PrintedGoodPayloadRequests.{u,v})
    (pool : ℕ→Set PrintedCantor) (hpool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ Q : PrintedBottomWordCode,
      (∀ m n p,Q.encode m n p∈pool m) ∧
      ∀ j (m n : Fin (D.arity j)→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
        Injective (fun q => (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))) →
        let _ := D.topologies j
        IsOpen {y | ((fun q=>Q.encode (m q) (n q) (w q)),y)∈D.good j} ∧
        Dense {y | ((fun q=>Q.encode (m q) (n q) (w q)),y)∈D.good j} := by
  let _ (i : D.index) := D.topologies i
  let _ (i : D.index) := D.second i
  let I := Σ i : D.index, countableBasis (D.Tail i)
  let _ : Countable D.index := D.countable
  let _ : Countable I := inferInstance
  let _ : Encodable I := Encodable.ofCountable I
  let a : Option I→ℕ := fun o=>match o with
    | none=>0
    | some i=>D.arity i.1
  let t : (o : Option I)→Set (Fin (a o)→PrintedCantor) := fun o=>match o with
    | none=>univ
    | some i=>printedSectionOpenTest (D.good i.1) i.2.1
  let ar := fun j : ℕ=>a (Encodable.decode (α:=I) j)
  let T : ∀ j, Set (Fin (ar j)→PrintedCantor) := fun j=>t (Encodable.decode (α:=I) j)
  have h (o : Option I) : IsOpen (t o) ∧ Dense (t o) := by
    cases o with
    | none => exact ⟨isOpen_univ,dense_univ⟩
    | some i =>
      exact printedSectionOpenTest_dense_open (D.hOpen i.1) (D.hDense i.1)
        (isOpen_of_mem_countableBasis i.2.2) (nonempty_of_mem_countableBasis i.2.2)
  have hT (j : ℕ) : IsOpen (T j) ∧ Dense (T j) := h _
  let P : PrintedWordBankPlan := ⟨ar,T,hT,pool,hpool⟩
  obtain ⟨Q,hQ,hPass⟩ := P.bottom_word_code
  refine ⟨Q,hQ,?_⟩
  intro i m n w hv
  refine ⟨printedGoodSection_isOpen (D.hOpen i) _,printedGoodSection_of_basis (D.good i) (fun V hV=>?_ )⟩
  let atom : I := ⟨i,⟨V,hV⟩⟩
  let j := Encodable.encode atom
  have he : Encodable.decode j=some atom := Encodable.encodek atom
  let a₀ := a
  have hInst : ∀ (j : ℕ) (d : Option I), Encodable.decode j=d →
      ∀ i : I, d=some i →
      ∀ (m n : Fin (D.arity i.1)→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
        Injective (fun q => (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))) →
        (fun q=>Q.encode (m q) (n q) (w q))∈printedSectionOpenTest (D.good i.1) i.2.1 := by
    intro j d hd a hda m n w hw
    have hdecode : Encodable.decode (α:=I) j=some a := hd.trans hda
    let Rule : Option I→Prop := fun o=>
      ∀ (m n : Fin (a₀ o)→ℕ)
        (w : ∀ q,Fin (n q)→PrintedCantor),
        Injective (fun q => (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))) →
        (fun q=>Q.encode (m q) (n q) (w q))∈t o
    have rule : Rule (Encodable.decode j) := hPass j
    have rule' : Rule (some a) := Eq.mp (congrArg Rule hdecode) rule
    exact rule' m n w hw
  exact hInst j _ he atom rfl m n w hv

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedGoodPayloadRequests.one_bottom_code

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def printedFinitePiPayloadSplit {I : Type v} {F : I→Type w} [∀ i,TopologicalSpace (F i)]
    {n : ℕ} (e : Fin n↪I) (h : ∀ i,F (e i)≃ₜPrintedCantor) :
    (∀ i,F i) ≃ₜ (Fin n→PrintedCantor)×(∀ i : {i // i∉range e},F i.1) :=
  (Homeomorph.piEquivPiSubtypeProd (fun i=>i∈range e) F).trans
    ((Homeomorph.piCongr (Equiv.ofInjective e e.injective) (fun i=>(h i).symm)).symm.prodCongr
      (Homeomorph.refl _))

theorem printedFinitePiPayloadSplit_read {I : Type v} {F : I→Type w} [∀ i,TopologicalSpace (F i)]
    {n : ℕ} (e : Fin n↪I) (h : ∀ i,F (e i)≃ₜPrintedCantor)
    (x : ∀ i,F i) (i : Fin n) : (printedFinitePiPayloadSplit e h x).1 i=h i (x (e i)) := by
  rfl

def PrintedPairOwner.IsBottom {a : Ordinal.{u}} : PrintedPairOwner a→Prop
  | .base .. => True
  | _ => False

def PrintedPairOwner.bottomHomeo {a : Ordinal.{u}} (j : PrintedPairOwner a)
    (h : j.IsBottom) : j.Fibre≃ₜPrintedCantor := by
  cases j with
  | base => exact Homeomorph.refl _
  | path => exact False.elim h
  | bit => exact False.elim h

def PairWindowSpec.bottomPayloadSplit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    {n : ℕ} (e : Fin n↪ range (P.occurrenceOwner S k)) (h : ∀ i,(e i).1.IsBottom) :
    P.ExactPairChart S k ≃ₜ (Fin n→PrintedCantor)×
      (∀ i : {j : range (P.occurrenceOwner S k) // j∉range e},i.1.1.Fibre) :=
  printedFinitePiPayloadSplit e (fun i=>(e i).1.bottomHomeo (h i))

theorem PairWindowSpec.bottomPayloadSplit_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    {n : ℕ} (e : Fin n↪ range (P.occurrenceOwner S k)) (h : ∀ i,(e i).1.IsBottom)
    (x : P.ExactPairChart S k) (i : Fin n) :
    (P.bottomPayloadSplit S k e h x).1 i=(e i).1.bottomHomeo (h i) (x (e i)) :=
  printedFinitePiPayloadSplit_read e _ x i

structure PrintedPairOpenFamily {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) where
  index : Type v
  countable : Countable index
  pattern : index→PairWindowSpec
  split : index→Rank a
  test : ∀ i, Set ((pattern i).ExactPairChart S (split i))
  testOpen : ∀ i,IsOpen (test i)
  testDense : ∀ i,Dense (test i)

abbrev PrintedPairOpenFamily.BottomAssignments {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (F : PrintedPairOpenFamily.{u,v} S) :=
  Σ i : F.index, Σ n : ℕ, {e : Fin n↪ range ((F.pattern i).occurrenceOwner S (F.split i)) // ∀ j,(e j).1.IsBottom}

theorem PrintedPairOpenFamily.bottomAssignments_countable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a)) :
    Countable F.BottomAssignments := by
  let _ : Countable (Rank a) := hc
  let _ : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
  let _ : Countable F.index := F.countable
  have h (i : F.index) : Countable (range ((F.pattern i).occurrenceOwner S (F.split i))) :=
    (Set.countable_range ((F.pattern i).occurrenceOwner S (F.split i))).to_subtype
  let _ := h
  have hEmb (i : F.index) (n : ℕ) : Countable (Fin n ↪ range ((F.pattern i).occurrenceOwner S (F.split i))) :=
    Function.Injective.countable (f:=fun e : Fin n ↪ range ((F.pattern i).occurrenceOwner S (F.split i)) => (e : Fin n → _))
      (fun _ _ eq=>Function.Embedding.ext (congrFun eq))
  let _ := hEmb
  unfold PrintedPairOpenFamily.BottomAssignments
  infer_instance

def PrintedPairOpenFamily.payloadRequest {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a)) :
    PrintedGoodPayloadRequests.{max (u+1) v,u+1} where
  index := F.BottomAssignments
  countable := F.bottomAssignments_countable hc
  arity := fun i=>i.2.1
  Tail := fun i => ∀ j : {j : range ((F.pattern i.1).occurrenceOwner S (F.split i.1)) // j∉range i.2.2.1},
    j.1.1.Fibre
  topologies := fun _=>inferInstance
  second := by
    intro i
    let _ : Countable (Rank a) := hc
    let _ : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
    let _ : Countable (range ((F.pattern i.1).occurrenceOwner S (F.split i.1))) :=
      (Set.countable_range ((F.pattern i.1).occurrenceOwner S (F.split i.1))).to_subtype
    let _ (j : range ((F.pattern i.1).occurrenceOwner S (F.split i.1))) : PolishSpace j.1.Fibre := j.1.fibrePolish
    infer_instance
  good := fun i=>(((F.pattern i.1).bottomPayloadSplit S (F.split i.1) i.2.2.1 i.2.2.2).symm) ⁻¹' F.test i.1
  hOpen := fun i=>(F.testOpen i.1).preimage (Homeomorph.continuous_symm _)
  hDense := fun i=>((F.pattern i.1).bottomPayloadSplit S (F.split i.1) i.2.2.1 i.2.2.2).symm.isOpenQuotientMap.dense_preimage_iff.mpr
    (F.testDense i.1)

set_option maxHeartbeats 2000000 in
/-- The actual pair-chart bottom pools. All choices of finitely many
distinct fixed bottom owners are covered simultaneously; the remaining
coordinates are literally the other chart owners, not a replacement
Baire presentation. -/
theorem PrintedPairOpenFamily.one_bottom_code {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a))
    (pool : ℕ→Set PrintedCantor) (hpool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ Q : PrintedBottomWordCode, (∀ m n p,Q.encode m n p∈pool m) ∧
      ∀ i : F.BottomAssignments,
        ∀ (m n : Fin i.2.1→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
        Injective (fun q => (m q,printedLengthTag (n q) (printedWordPacket (n q) (w q)))) →
        IsOpen {d : (∀ j : {j : range ((F.pattern i.1).occurrenceOwner S (F.split i.1)) // j∉range i.2.2.1},
          j.1.1.Fibre) |
          ((F.pattern i.1).bottomPayloadSplit S (F.split i.1) i.2.2.1 i.2.2.2).symm
            ((fun q=>Q.encode (m q) (n q) (w q)),d) ∈ F.test i.1} ∧
        Dense {d : (∀ j : {j : range ((F.pattern i.1).occurrenceOwner S (F.split i.1)) // j∉range i.2.2.1},
          j.1.1.Fibre) |
          ((F.pattern i.1).bottomPayloadSplit S (F.split i.1) i.2.2.1 i.2.2.2).symm
            ((fun q=>Q.encode (m q) (n q) (w q)),d) ∈ F.test i.1} :=
  (F.payloadRequest hc).one_bottom_code pool hpool

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairOpenFamily.one_bottom_code

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

def printedSingleCurry {a : Ordinal.{u}} (D : DiagramSpec a) :
    Diagram D ≃ₜ ∀ j : Rank a×ℕ,(D.shape j.1).Entry where
  toFun x j := x j.1 j.2
  invFun z r i := z (r,i)
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun := continuous_pi fun j=>(continuous_apply j.2).comp (continuous_apply j.1)
  continuous_invFun := continuous_pi fun r=>continuous_pi fun i=>continuous_apply (r,i)

def printedSingleBottomPositions {a : Ordinal.{u}} (r : Rank a) {n : ℕ} (e : Fin n↪ℕ) :
    Fin n↪Rank a×ℕ :=
  ⟨fun i=>(r,e i),fun _ _ he=>e.injective (Prod.mk.inj he).2⟩

def printedSingleBottomPayloadSplit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : r.1=0) {n : ℕ} (e : Fin n↪ℕ) :
    Diagram (printedDiagramSpec S) ≃ₜ (Fin n→PrintedCantor) ×
      (∀ j : {j : Rank a×ℕ // j∉range (printedSingleBottomPositions r e)},((printedDiagramSpec S).shape j.1.1).Entry) :=
  (printedSingleCurry (printedDiagramSpec S)).trans (printedFinitePiPayloadSplit (F:=fun j : Rank a×ℕ=>((printedDiagramSpec S).shape j.1).Entry)
    (printedSingleBottomPositions r e)
    (fun _=>by
      change ((printedDiagramSpec S).shape r).Entry ≃ₜ PrintedCantor
      have e := shape_at_base ((printedDiagramSpec S).shape r) hr
      generalize ((printedDiagramSpec S).shape r)=s at e ⊢
      subst s
      exact Homeomorph.refl PrintedCantor))

structure PrintedSingleOpenFamily {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) where
  bottom : Rank a
  zero : bottom.1=0
  test : ℕ→Set (Diagram (printedDiagramSpec S))
  hOpen : ∀ j,IsOpen (test j)
  hDense : ∀ j,Dense (test j)

abbrev PrintedSingleAssignments := Σ _i : ℕ, Σ n : ℕ, Fin n↪ℕ

def PrintedSingleOpenFamily.payloadRequest {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (F : PrintedSingleOpenFamily S) (hc : Countable (Rank a)) :
    PrintedGoodPayloadRequests.{v,u+1} where
  index := ULift.{v} PrintedSingleAssignments
  countable := by
    have h (n : ℕ) : Countable (Fin n↪ℕ) := Function.Injective.countable
      (f:=fun e : Fin n↪ℕ => (e : Fin n→ℕ)) (fun _ _ eq=>Function.Embedding.ext (congrFun eq))
    let _ := h
    unfold PrintedSingleAssignments
    infer_instance
  arity := fun j=>j.down.2.1
  Tail := fun j =>
    ∀ q : {q : Rank a×ℕ // q∉range (printedSingleBottomPositions F.bottom j.down.2.2)},
      ((printedDiagramSpec S).shape q.1.1).Entry
  topologies := fun _=>inferInstance
  second := by
    intro j
    let _ : Countable (Rank a) := hc
    let _ (r : Rank a) : PolishSpace ((printedDiagramSpec S).shape r).Entry :=
      shapeEntryPolish ((printedDiagramSpec S).shape r)
    infer_instance
  good := fun j=>(printedSingleBottomPayloadSplit S F.bottom F.zero j.down.2.2).symm ⁻¹' F.test j.down.1
  hOpen := fun j=>(F.hOpen j.down.1).preimage (Homeomorph.continuous_symm _)
  hDense := fun j=>(printedSingleBottomPayloadSplit S F.bottom F.zero j.down.2.2).symm.isOpenQuotientMap.dense_preimage_iff.mpr
    (F.hDense j.down.1)

def PrintedGoodPayloadRequests.sum (A B : PrintedGoodPayloadRequests.{u,v}) : PrintedGoodPayloadRequests.{u,v} where
  index := A.index ⊕ B.index
  countable := by
    let _ : Countable A.index := A.countable
    let _ : Countable B.index := B.countable
    infer_instance
  arity := Sum.elim A.arity B.arity
  Tail := Sum.elim A.Tail B.Tail
  topologies := fun j=>match j with | .inl i=>A.topologies i | .inr i=>B.topologies i
  second := fun j=>match j with | .inl i=>A.second i | .inr i=>B.second i
  good := fun j=>match j with | .inl i=>A.good i | .inr i=>B.good i
  hOpen := fun j=>match j with | .inl i=>A.hOpen i | .inr i=>B.hOpen i
  hDense := fun j=>match j with | .inl i=>A.hDense i | .inr i=>B.hDense i

def printedLookupCylinderPartition (p : ℕ) : Set ℕ := {m | (Nat.unpair m).1=p}

theorem printedLookupCylinderPartition_infinite (p : ℕ) : (printedLookupCylinderPartition p).Infinite := by
  have h : Injective (Nat.pair p) := by
    intro x y e
    simpa only [Nat.unpair_pair] using congrArg (fun n=> (Nat.unpair n).2) e
  apply (Set.infinite_range_of_injective h).mono
  rintro m ⟨n,rfl⟩
  simp [printedLookupCylinderPartition,Nat.unpair_pair]

def printedLookupPool (p : ℕ) : Set PrintedCantor :=
  let w : List Bool := (Encodable.decode p).getD []
  {z | ∀ j : Fin w.length,z j.1=w.get j}

theorem printedLookupPool_open_nonempty (p : ℕ) : IsOpen (printedLookupPool p) ∧ (printedLookupPool p).Nonempty := by
  let w : List Bool := (Encodable.decode p).getD []
  have h : printedLookupPool p = ⋂ j : Fin w.length, (fun z : PrintedCantor=>z j.1) ⁻¹' {w.get j} := by
    ext z
    simp [printedLookupPool,w]
  refine ⟨?_,?_⟩
  · rw [h]
    exact isOpen_iInter_of_finite (fun j=>(isOpen_discrete _).preimage (continuous_apply j.1))
  · refine ⟨fun j=>if h : j<w.length then w[j]'h else false,?_⟩
    change ∀ j : Fin w.length, (if h : j.1<w.length then w[j.1]'h else false)=w.get j
    intro j
    rw [dite_eq_left j.2]
    rfl

theorem printedLookupPool_refines_every_open (O : Set PrintedCantor) (hO : IsOpen O) (hN : O.Nonempty) :
    ∃ p, printedLookupPool p⊆O := by
  obtain ⟨x,hx⟩ := hN
  obtain ⟨len,hLen⟩ := printedCantor_finiteDigits_refine x O hO hx
  let w := List.ofFn (fun j : Fin len=>x j.1)
  refine ⟨Encodable.encode w,fun z hz=>hLen z (fun j hj=>?_ )⟩
  have hw : (Encodable.decode (Encodable.encode w)).getD ([] : List Bool)=w := by simp
  unfold printedLookupPool at hz
  revert hz
  rw [hw]
  intro hz
  have hh : j<w.length := by simpa [w] using hj
  simpa [w] using hz ⟨j,hh⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleOpenFamily.payloadRequest
#print axioms InvariantsUniversality.Chapter4.Interval.printedLookupPool_refines_every_open

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def PrintedGoodPayloadRequests.Supports (D : PrintedGoodPayloadRequests.{u,v}) (Q : PrintedBottomWordCode) : Prop :=
  ∀ j (m n : Fin (D.arity j)→ℕ) (w : ∀ q,Fin (n q)→PrintedCantor),
    Injective (fun q=>Q.encode (m q) (n q) (w q)) →
    let _ := D.topologies j
    IsOpen {y | ((fun q=>Q.encode (m q) (n q) (w q)),y)∈D.good j} ∧
      Dense {y | ((fun q=>Q.encode (m q) (n q) (w q)),y)∈D.good j}

theorem printedBottomPacket_eq_implies_code_eq (Q : PrintedBottomWordCode)
    {m n p q : ℕ} (x : Fin n→PrintedCantor) (y : Fin q→PrintedCantor)
    (e : (m,printedLengthTag n (printedWordPacket n x))=
      (p,printedLengthTag q (printedWordPacket q y))) : Q.encode m n x=Q.encode p q y := by
  obtain ⟨hm,hk⟩ := Prod.mk.inj e
  have hn := printedLengthTag_readsLen hk
  subst p
  subst q
  have hx : x=y := printedWordPacket_injective n (printedLengthTag_injective n hk)
  subst y
  rfl

theorem PrintedGoodPayloadRequests.one_bottom_code_supports (D : PrintedGoodPayloadRequests.{u,v})
    (pool : ℕ→Set PrintedCantor) (hpool : ∀ i,IsOpen (pool i) ∧ (pool i).Nonempty) :
    ∃ Q : PrintedBottomWordCode, (∀ m n p,Q.encode m n p∈pool m) ∧ D.Supports Q := by
  obtain ⟨Q,hQ,hD⟩ := D.one_bottom_code pool hpool
  refine ⟨Q,hQ,fun j m n w hinj=>hD j m n w ?_⟩
  exact fun u v he=>hinj (printedBottomPacket_eq_implies_code_eq Q (w u) (w v) he)

theorem PrintedGoodPayloadRequests.Supports.sum_left {A B : PrintedGoodPayloadRequests.{u,v}}
    {Q : PrintedBottomWordCode} (h : (A.sum B).Supports Q) : A.Supports Q :=
  fun i=>h (Sum.inl i)

theorem PrintedGoodPayloadRequests.Supports.sum_right {A B : PrintedGoodPayloadRequests.{u,v}}
    {Q : PrintedBottomWordCode} (h : (A.sum B).Supports Q) : B.Supports Q :=
  fun i=>h (Sum.inr i)

/-- The actual common independent preparatory choices: a single
bottom word code supports every single and typed-pair open demand
after fixing any finite distinct payloads; the same pool index is
used by the one strong lookup table throughout the corpus. -/
theorem printedActualCorpus_joint_preparations {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (single : PrintedSingleOpenFamily S) (pair : PrintedPairOpenFamily.{u,v} S) :
    let R : PrintedGoodPayloadRequests.{max (u+1) v,u+1} := single.payloadRequest hc
    ∃ (Q : PrintedBottomWordCode) (A : List ℕ→Bool),
      (∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p) ∧
      R.Supports Q ∧ (pair.payloadRequest hc).Supports Q ∧
      (∀ i p k, PrintedTrialLegal p → ∃ n∈printedLookupCylinderPartition i, k≤n ∧
        ∀ t∈p, A (printedTrialEval n t.1)=t.2) ∧
      ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
        ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C) := by
  let R : PrintedGoodPayloadRequests.{max (u+1) v,u+1} := single.payloadRequest hc
  let P := pair.payloadRequest hc
  obtain ⟨Q,hQ,hRP⟩ := (R.sum P).one_bottom_code_supports
    (fun m=>printedLookupPool (Nat.unpair m).1)
    (fun m=>printedLookupPool_open_nonempty _)
  obtain ⟨A,hA,hT⟩ := printedStrongLookup_gives_actualTable tag printedLookupCylinderPartition
    printedLookupCylinderPartition_infinite
  refine ⟨Q,A,?_ ,hRP.sum_left,hRP.sum_right,hA,hT⟩
  intro p m n w hm
  have eq : (Nat.unpair m).1=p := hm
  simpa [eq] using hQ m n w

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_joint_preparations
