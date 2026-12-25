import IUGregoryExactPrintedBottomWordPacket
import Mathlib.Order.Filter.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Clopen

universe u v w
namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Filter Topology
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
end InvariantsUniversality.Chapter4.Interval1873Gregory
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.printedWordBank_exact_finite_stage

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Filter Topology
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
end InvariantsUniversality.Chapter4.Interval1873Gregory
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedWordBankPlan.code_mem_branch
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedWordBankPlan.code_injective

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Filter Topology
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
end InvariantsUniversality.Chapter4.Interval1873Gregory
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedWordBankPlan.code_passes_all_distinct
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedWordBankPlan.bottom_word_code
