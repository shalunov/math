import IUPrintedCompactRectangleCriterionStock
import Mathlib.Basic.Denumerable

namespace InvariantsUniversality.Chapter4.CompactRectangles
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Chapter4.Interval
open scoped Classical Topology
noncomputable section
universe u v w
set_option linter.unusedSectionVars false

variable (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]

abbrev ProductCarrier := ∀ i, X i

structure FiniteOpenBox where
  cell : ∀ i, Set (X i)
  open_cell : ∀ i, IsOpen (cell i)
  live_cell : ∀ i, (cell i).Nonempty
  finite_live : {i | cell i ≠ univ}.Finite

namespace FiniteOpenBox

def carrier (B : FiniteOpenBox X) : Set (ProductCarrier X) := Set.pi univ B.cell

theorem mem_carrier (B : FiniteOpenBox X) (x : ProductCarrier X) :
    x∈B.carrier X ↔ ∀ i,x i∈B.cell i := by simp [carrier]

theorem isOpen_carrier (B : FiniteOpenBox X) : IsOpen (B.carrier X) := by
  have he : B.carrier X = {i | B.cell i≠univ}.pi B.cell := by
    ext x
    simp only [mem_carrier,Set.mem_pi,mem_ofPred_eq]
    exact ⟨fun h i _=>h i,fun h i=>by
      by_cases hi : B.cell i=univ
      · simp [hi]
      · exact h i hi⟩
  rw [he]
  exact isOpen_set_pi B.finite_live (fun i _=>B.open_cell i)

theorem nonempty_carrier (B : FiniteOpenBox X) : (B.carrier X).Nonempty := by
  choose x hx using B.live_cell
  exact ⟨x,(mem_carrier X B x).mpr hx⟩

def drop (B : FiniteOpenBox X) (n : ℕ) : FiniteOpenBox X where
  cell i := if i=n then univ else B.cell i
  open_cell i := by
    by_cases h : i=n
    · simpa only [ite_eq_left h] using (isOpen_univ : IsOpen (univ : Set (X i)))
    · simpa only [ite_eq_right h] using B.open_cell i
  live_cell i := by
    by_cases h : i=n
    · simpa only [ite_eq_left h] using (univ_nonempty : (univ : Set (X i)).Nonempty)
    · simpa only [ite_eq_right h] using B.live_cell i
  finite_live := B.finite_live.subset fun i hi=>by
    by_cases he : i=n
    · exact False.elim (hi (ite_eq_left he))
    · exact fun hz=>hi ((ite_eq_right he).trans hz)

theorem drop_cell_eq (B : FiniteOpenBox X) (n i : ℕ) :
    (B.drop X n).cell i = if i=n then univ else B.cell i := rfl

theorem exists_refine_point {U : Set (ProductCarrier X)} (hU : IsOpen U)
    (x : ProductCarrier X) (hx : x∈U) :
    ∃ B : FiniteOpenBox X,x∈B.carrier X ∧ B.carrier X⊆U := by
  obtain ⟨I,V,oV,hV⟩ := isOpen_pi_iff.mp hU x hx
  let B : FiniteOpenBox X :=
    ⟨fun i=>if i∈I then V i else univ,
      fun i=>by
        by_cases hi : i∈I
        · rw [ite_eq_left hi]; exact (oV i hi).1
        · rw [ite_eq_right hi]; exact isOpen_univ,
      fun i=>by
        by_cases hi : i∈I
        · rw [ite_eq_left hi]; exact ⟨x i,(oV i hi).2⟩
        · rw [ite_eq_right hi]; exact univ_nonempty,
      I.finite_toSet.subset fun i hi=>by
        by_contra hf
        exact hi (ite_eq_right hf)⟩
  refine ⟨B,(mem_carrier X B x).mpr fun i=>?_,fun y hy=>hV ?_⟩
  · by_cases hi : i∈I
    · simpa [B,hi] using (oV i hi).2
    · simp [B,hi]
  · intro i hi
    have hi' : i∈I := hi
    simpa [B,hi'] using (mem_carrier X B y).mp hy i

end FiniteOpenBox

/-- Density on the actual open box, using arbitrary ambient open tests. -/
def DenseOnBox (B : FiniteOpenBox X) (A : Set (ProductCarrier X)) : Prop :=
  ∀ U : Set (ProductCarrier X),IsOpen U → (U∩B.carrier X).Nonempty →
    (U∩B.carrier X∩A).Nonempty

/-- Test after installing the actual first n compacts: arbitrary tapes
must pass with every allowed substitution at those coordinates. -/
def ProductTailTest (n : ℕ) (K : ∀ i, Set (X i)) (H : Set (ProductCarrier X)) :
    Set (ProductCarrier X) :=
  {x | ∀ y : ProductCarrier X,(∀ i<n,y i∈K i) → (∀ i, n ≤ i → y i=x i) → y∈H}

def splicePrefix (n : ℕ) (x y : ProductCarrier X) : ProductCarrier X :=
  fun i=>if i<n then x i else y i

theorem splicePrefix_continuous (n : ℕ) :
    Continuous (fun p : ProductCarrier X×ProductCarrier X=>splicePrefix X n p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i<n
  · simpa [splicePrefix,hi,Function.comp_def] using ((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : ProductCarrier X×ProductCarrier X→_)))
  · simpa [splicePrefix,hi,Function.comp_def] using ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : ProductCarrier X×ProductCarrier X→_)))

theorem productTailTest_congr (n : ℕ) (K : ∀ i, Set (X i))
    (H : Set (ProductCarrier X)) {x y : ProductCarrier X} (h : ∀ i, n ≤ i → x i=y i) :
    x∈ProductTailTest X n K H ↔ y∈ProductTailTest X n K H :=
  ⟨fun Hx z hK he=>Hx z hK (fun i hi=>(he i hi).trans (h i hi).symm),
   fun Hy z hK he=>Hy z hK (fun i hi=>(he i hi).trans (h i hi))⟩

theorem productTailTest_isOpen (n : ℕ) (K : ∀ i, Set (X i)) (cK : ∀ i,IsCompact (K i))
    (H : Set (ProductCarrier X)) (oH : IsOpen H) :
    IsOpen (ProductTailTest X n K H) := by
  let a (i : ℕ) : X i := Classical.choice inferInstance
  let C : Set (ProductCarrier X) := Set.pi univ (fun i=>if i<n then K i else {a i})
  have cC : IsCompact C := isCompact_univ_pi fun i=>by
    by_cases hi : i<n
    · rw [ite_eq_left hi]; exact cK i
    · rw [ite_eq_right hi]; exact isCompact_singleton
  let J : Set (ProductCarrier X×ProductCarrier X) :=
    {p | splicePrefix X n p.2 p.1 ∈ H}
  have oJ : IsOpen J := oH.preimage ((splicePrefix_continuous X n).comp (continuous_snd.prodMk continuous_fst))
  have he : ProductTailTest X n K H = {x | ∀ y∈C,(x,y)∈J} := by
    ext x
    constructor
    · intro h y hy
      apply h (splicePrefix X n y x)
      · intro i hi
        have hz := hy i (mem_univ i)
        simpa [splicePrefix,hi] using hz
      · intro i hi
        simp [splicePrefix,not_lt.mpr hi]
    · intro h z hz he
      let y : ProductCarrier X := fun i=>if i<n then z i else a i
      have hy : y∈C := by
        intro i _
        by_cases hi : i<n
        · simpa [C,y,hi] using hz i hi
        · simp [y,hi]
      have hY := h y hy
      have eq : splicePrefix X n y x=z := by
        funext i
        by_cases hi : i<n
        · simp [splicePrefix,y,hi]
        · simpa [splicePrefix,hi] using (he i (not_lt.mp hi)).symm
      exact eq ▸ hY
  rw [he]
  exact isOpen_containsCompact_section oJ cC

theorem updateProduct_isOpenMap (n : ℕ) :
    IsOpenMap (fun p : ProductCarrier X×X n=>Function.update p.1 n p.2) := by
  let S := Homeomorph.piSplitAt n X
  have hS : IsOpenMap (fun x : ProductCarrier X=>(S x).2) :=
    isOpenMap_snd.comp S.isOpenMap
  have h := S.symm.isOpenMap.comp ((IsOpenMap.id.prodMap hS).comp
    (Homeomorph.prodComm (ProductCarrier X) (X n)).isOpenMap)
  convert h using 1
  funext p
  ext i
  by_cases hi : i=n
  · subst i
    simp [S]
  · simp [S,hi]

#print axioms productTailTest_isOpen
#print axioms updateProduct_isOpenMap

variable [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

def FiniteOpenBox.trimIntersection (n : ℕ) (B C : FiniteOpenBox X)
    (h : (B.carrier X∩C.carrier X).Nonempty) : FiniteOpenBox X where
  cell i := if i<n then univ else B.cell i∩C.cell i
  open_cell i := by
    by_cases hi : i<n
    · rw [ite_eq_left hi]; exact isOpen_univ
    · rw [ite_eq_right hi]; exact (B.open_cell i).inter (C.open_cell i)
  live_cell i := by
    split
    · exact univ_nonempty
    · obtain ⟨p,hp,hq⟩ := h
      exact ⟨p i,(B.mem_carrier X p).mp hp i,(C.mem_carrier X p).mp hq i⟩
  finite_live := (B.finite_live.union C.finite_live).subset fun i hi=>by
    by_contra hh
    have hb : B.cell i=univ := by_contra fun hb=>hh (.inl hb)
    have hc : C.cell i=univ := by_contra fun hc=>hh (.inr hc)
    exact hi (by simp [hb,hc])

structure CompactFusionState (H : ℕ→Set (ProductCarrier X)) (n : ℕ) where
  K : ∀ i, Set (X i)
  compact : ∀ i,IsCompact (K i)
  live : ∀ i,(K i).Nonempty
  box : FiniteOpenBox X
  old : ∀ i<n,box.cell i=univ
  dense_tests : ∀ m,DenseOnBox X box (ProductTailTest X n K (H m))

structure CompactFusionStep {H : ℕ→Set (ProductCarrier X)} {n : ℕ}
    (A : CompactFusionState X H n) where
  next : CompactFusionState X H (n+1)
  hold : ∀ i<n,next.K i=A.K i
  new_in_old : next.K n⊆A.box.cell n
  box_decreases : ∀ i, n < i → next.box.cell i⊆A.box.cell i
  lock : ∀ y : ProductCarrier X,(∀ i ≤ n, y i∈next.K i) →
    (∀ i, n < i → y i∈next.box.cell i) → y∈H n

theorem compact_fusion_step
    (E : ∀ i,Chapter1.Relation (X i))
    (hE : ∀ i,CompactRectangleProperty.{u} (E i))
    (H : ℕ→Set (ProductCarrier X)) (oH : ∀ m,IsOpen (H m))
    (n : ℕ) (A : CompactFusionState X H n) :
    ∃ F : CompactFusionStep X A,Chapter1.Reduces (E n) (Chapter1.restrictRel (E n) (F.next.K n)) := by
  let T (m : ℕ) := ProductTailTest X n A.K (H m)
  have oT (m : ℕ) : IsOpen (T m) := productTailTest_isOpen X n A.K A.compact _ (oH m)
  obtain ⟨p,⟨_,hp⟩,ht⟩ := A.dense_tests n univ isOpen_univ
    ⟨(A.box.nonempty_carrier X).choose,mem_univ _,(A.box.nonempty_carrier X).choose_spec⟩
  obtain ⟨D,hpD,hDT⟩ := FiniteOpenBox.exists_refine_point X (oT n) p ht
  let C := A.box.trimIntersection X n D ⟨p,hp,hpD⟩
  have hCB (x : ProductCarrier X) (hx : x∈C.carrier X) : x∈A.box.carrier X := by
    apply (A.box.mem_carrier X x).mpr
    intro i
    by_cases hi : i<n
    · rw [A.old i hi]
      trivial
    · have h : x i∈A.box.cell i∩D.cell i := by
        simpa [C,FiniteOpenBox.trimIntersection,hi] using (C.mem_carrier X x).mp hx i
      exact h.1
  have hCT (x : ProductCarrier X) (hx : x∈C.carrier X) : x∈T n := by
    let q := splicePrefix X n p x
    have hq : q∈D.carrier X := (D.mem_carrier X q).mpr fun i=>by
      by_cases hi : i<n
      · simpa [q,splicePrefix,hi] using (D.mem_carrier X p).mp hpD i
      · have h : x i∈A.box.cell i∩D.cell i := by
          simpa [C,FiniteOpenBox.trimIntersection,hi] using (C.mem_carrier X x).mp hx i
        simpa [q,splicePrefix,hi] using h.2
    have htq : q∈T n := hDT hq
    exact (productTailTest_congr X n A.K _ (x:=q) (y:=x)
      (fun i hi=>by simp [q,splicePrefix,not_lt.mpr hi])).mp htq
  let B := C.drop X n
  let W := ↥(B.carrier X)
  let V := C.cell n
  let _ : PolishSpace W := (B.isOpen_carrier X).polishSpace
  let _ : Nonempty W := (B.nonempty_carrier X).to_subtype
  let f (z : W×V) : ProductCarrier X := Function.update z.1.val n z.2.val
  have cf : Continuous f := (continuous_subtype_val.comp continuous_fst).update n
    (continuous_subtype_val.comp continuous_snd)
  have of_ : IsOpenMap f :=
    (updateProduct_isOpenMap X n).comp
      ((B.isOpen_carrier X).isOpenMap_subtype_val.prodMap (C.open_cell n).isOpenMap_subtype_val)
  have hf (z : W×V) : f z∈C.carrier X := (C.mem_carrier X (f z)).mpr fun i=>by
    by_cases hi : i=n
    · subst i
      simp [f]
    · simpa [f,hi, B, FiniteOpenBox.drop_cell_eq] using (B.mem_carrier X z.1.val).mp z.1.property i
  let P (m : ℕ) := f ⁻¹' T m
  have oP (m : ℕ) : IsOpen (P m) := (oT m).preimage cf
  have dP (m : ℕ) : Dense (P m) := by
    apply dense_iff_inter_open.mpr
    intro U oU nU
    have nS : (f '' U ∩ A.box.carrier X).Nonempty := by
      obtain ⟨z,hz⟩ := nU
      exact ⟨f z,⟨z,hz,rfl⟩,hCB _ (hf z)⟩
    obtain ⟨y,⟨⟨z,hz,he⟩,_⟩,hy⟩ := A.dense_tests m (f '' U) (of_ U oU) nS
    refine ⟨z,hz,?_⟩
    change f z∈T m
    rwa [he]
  let J : Set (W×V) := ⋂ m,P m
  have mJ : MeasurableSet J := MeasurableSet.iInter fun m=>(oP m).measurableSet
  have rJ : J∈residual (W×V) := countable_iInter_mem.mpr fun m=>residual_of_dense_open (oP m) (dP m)
  obtain ⟨K,cK,kV,rK,hK⟩ := hE n W V (C.open_cell n) (C.live_cell n) J mJ rJ
  let Knew := Function.update A.K n K
  have Kself : Knew n=K := Function.update_self n K A.K
  have Kother (i : ℕ) (hi : i≠n) : Knew i=A.K i := Function.update_of_ne hi K A.K
  have liveK : K.Nonempty := by
    obtain ⟨g,_,_⟩ := rK
    exact ⟨(g (Classical.choice inferInstance)).val,(g _).property⟩
  have hNew (z : W) (hz : ∀ y : V,y.val∈K → (z,y)∈J) (m : ℕ) :
      z.val∈ProductTailTest X (n+1) Knew (H m) := by
    intro y hy hTail
    have hnK : y n∈K := Kself ▸ hy n (Nat.lt_succ_self n)
    let v : V := ⟨y n,kV hnK⟩
    have hr := mem_iInter.mp (hz v hnK) m
    apply hr y
    · intro i hi
      rw [←Kother i (ne_of_lt hi)]
      exact hy i (hi.trans (Nat.lt_succ_self n))
    · intro i hi
      by_cases he : i=n
      · subst i
        simp [f,v]
      · have hn : n + 1 ≤ i := Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm he))
        simpa [f,he] using hTail i hn
  have denseNew (m : ℕ) : DenseOnBox X B (ProductTailTest X (n+1) Knew (H m)) := by
    intro U oU hU
    have non : ((Subtype.val : W→ProductCarrier X)⁻¹' U).Nonempty := by
      obtain ⟨y,hy,hyB⟩ := hU
      exact ⟨⟨y,hyB⟩,hy⟩
    obtain ⟨z,hz,ht⟩ := (dense_of_mem_residual hK).inter_open_nonempty _
      (oU.preimage continuous_subtype_val) non
    exact ⟨z.val,⟨hz,z.property⟩,hNew z ht m⟩
  have cNew (i : ℕ) : IsCompact (Knew i) := by
    by_cases hi : i=n
    · subst i
      rw [Kself]
      exact cK
    · rw [Kother i hi]
      exact A.compact i
  have liveNew (i : ℕ) : (Knew i).Nonempty := by
    by_cases hi : i=n
    · subst i
      rw [Kself]
      exact liveK
    · rw [Kother i hi]
      exact A.live i
  have oldNew (i : ℕ) (hi : i < n + 1) : B.cell i=univ := by
    by_cases he : i=n
    · simp [B,FiniteOpenBox.drop_cell_eq,he]
    · have hh : i<n := lt_of_le_of_ne (Nat.le_of_lt_succ hi) he
      simp [B,FiniteOpenBox.drop_cell_eq,he,C,FiniteOpenBox.trimIntersection,hh]
  let A' : CompactFusionState X H (n+1) :=
    ⟨Knew,cNew,liveNew,B,oldNew,denseNew⟩
  refine ⟨⟨A',fun i hi=>Kother i (ne_of_lt hi),?_,?_,?_⟩,?_⟩
  · change Knew n⊆A.box.cell n
    rw [Kself]
    exact kV.trans (by
      intro y hy
      have hh : y∈A.box.cell n∩D.cell n := by
        simpa [V,C,FiniteOpenBox.trimIntersection] using hy
      exact hh.1)
  · intro i hi y hy
    have hh : y∈A.box.cell i∩D.cell i := by
      simpa [A',B,FiniteOpenBox.drop_cell_eq,ne_of_gt hi,C,FiniteOpenBox.trimIntersection,
        not_lt_of_ge hi.le] using hy
    exact hh.1
  · intro y hy hyTail
    have hyC : y∈C.carrier X := (C.mem_carrier X y).mpr fun i=>by
      rcases lt_trichotomy i n with hi|rfl|hi
      · simp [C,FiniteOpenBox.trimIntersection,hi]
      · exact kV (Kself ▸ hy _ le_rfl)
      · simpa [A',B,FiniteOpenBox.drop_cell_eq,ne_of_gt hi] using hyTail i hi
    exact hCT y hyC y (fun i hi=>(Kother i (ne_of_lt hi)) ▸ hy i hi.le) (fun _ _=>rfl)
  · change Chapter1.Reduces (E n) (Chapter1.restrictRel (E n) (Knew n))
    exact Kself.symm ▸ rK

#print axioms compact_fusion_step


theorem compact_fusion_full
    (E : ∀ i,Chapter1.Relation (X i)) (hE : ∀ i,CompactRectangleProperty.{u} (E i))
    (B : FiniteOpenBox X) (H : ℕ→Set (ProductCarrier X))
    (oH : ∀ m,IsOpen (H m)) (hD : ∀ m,DenseOnBox X B (H m)) :
    ∃ K : ∀ i, Set (X i),
      (∀ i,IsCompact (K i) ∧ Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (K i))) ∧
      Set.pi univ K ⊆ B.carrier X ∩ ⋂ m,H m := by
  let a (i : ℕ) : X i := Classical.choice inferInstance
  let init : CompactFusionState X H 0 :=
    ⟨fun i=>{a i},fun _=>isCompact_singleton,fun _=>singleton_nonempty _,B,
      (fun _ hi=>(Nat.not_lt_zero _ hi).elim),fun m U oU hU=>by
        obtain ⟨x,hx,hH⟩ := hD m U oU hU
        refine ⟨x,hx,fun y _ he=>?_⟩
        have eq : y=x := funext fun i=>he i (Nat.zero_le i)
        exact eq.symm ▸ hH⟩
  let S (n : ℕ) (s : CompactFusionState X H n) :=
    (compact_fusion_step X E hE H oH n s).choose
  let run (n : ℕ) : CompactFusionState X H n :=
    Nat.rec init (fun n s=>(S n s).next) n
  let K (i : ℕ) := (run (i+1)).K i
  have oldK (i : ℕ) {j : ℕ} (hi : i + 1 ≤ j) : (run j).K i=K i := by
    induction j, hi using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((S j (run j)).hold i (Nat.lt_of_succ_le hj)).trans ih
  have boxK (i : ℕ) {j : ℕ} (hj : j ≤ i) : K i⊆(run j).box.cell i := by
    have bound (m : ℕ) (hm : j ≤ m) : m ≤ i → (run m).box.cell i⊆(run j).box.cell i := by
      induction m, hm using Nat.le_induction with
      | base => exact fun _=>Subset.rfl
      | succ m hm ih =>
        intro hh
        exact ((S m (run m)).box_decreases i (Nat.lt_of_succ_le hh)).trans (ih (Nat.le_of_succ_le hh))
    exact ((S i (run i)).new_in_old).trans (bound i hj le_rfl)
  refine ⟨K,fun i=>⟨(run (i+1)).compact i,(compact_fusion_step X E hE H oH i (run i)).choose_spec⟩,?_⟩
  intro x hx
  refine ⟨(B.mem_carrier X x).mpr (fun i=>boxK i (Nat.zero_le i) (hx i (mem_univ i))),?_⟩
  refine mem_iInter.mpr fun m=> (S m (run m)).lock x (fun i hi=>?_) (fun i hi=>?_ )
  · exact (oldK i (Nat.succ_le_succ hi)).symm ▸ hx i (mem_univ i)
  · exact boxK i (Nat.succ_le_of_lt hi) (hx i (mem_univ i))

def productRelation (E : ∀ i,Chapter1.Relation (X i)) : Chapter1.Relation (ProductCarrier X) :=
  fun x y=>∀ i,E i (x i) (y i)

theorem reduces_product_compacts (E : ∀ i,Chapter1.Relation (X i)) (K : ∀ i,Set (X i))
    (h : ∀ i,Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (K i))) :
    Chapter1.Reduces (productRelation X E)
      (Chapter1.restrictRel (productRelation X E) (Set.pi univ K)) := by
  choose f mf hf using h
  let F (x : ProductCarrier X) : (Set.pi univ K : Set (ProductCarrier X)) :=
    ⟨fun i=>(f i (x i)).val,fun i _=>(f i (x i)).property⟩
  have mF : Measurable F := (measurable_pi_iff.mpr fun i=>
    measurable_subtype_coe.comp ((mf i).comp (measurable_pi_apply i))).subtype_mk
  exact ⟨F,mF,fun x y=>forall_congr' (fun i=>hf i (x i) (y i))⟩

/-- A compact rectangular carrier, including the individual factor reductions. -/
def CompactProductCarrier (E : ∀ i, Chapter1.Relation (X i)) (K : Set (ProductCarrier X)) : Prop :=
  ∃ C : ∀ i, Set (X i), K=Set.pi univ C ∧
    ∀ i,IsCompact (C i) ∧ Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (C i))

theorem compact_product_carriers_nonmeager (E : ∀ i, Chapter1.Relation (X i))
    (hE : ∀ i,CompactRectangleProperty.{u} (E i)) :
    CompactCarriersNonmeagerOf (fun K=>
      Chapter1.Reduces (productRelation X E) (Chapter1.restrictRel (productRelation X E) K) ∧
      CompactProductCarrier X E K) := by
  intro A mA nA
  obtain ⟨V,oV,vV,rV⟩ := nonmeager_borel_local_comeager A mA nA
  obtain ⟨x,hx⟩ := vV
  obtain ⟨B,_,hBV⟩ := FiniteOpenBox.exists_refine_point X oV x hx
  let _ : PolishSpace V := oV.polishSpace
  obtain ⟨G,hGA,hG,dG⟩ := mem_residual.mp rV
  obtain ⟨U,oU,rfl⟩ := hG.eq_iInter_nat
  let H (m : ℕ) : Set (ProductCarrier X) := (Subtype.val : V→ProductCarrier X) '' U m
  have oH m : IsOpen (H m) := oV.isOpenMap_subtype_val _ (oU m)
  have dH (m : ℕ) : DenseOnBox X B (H m) := by
    intro W oW hW
    let J : Set V := Subtype.val ⁻¹' (W∩B.carrier X)
    have oJ : IsOpen J := (oW.inter (B.isOpen_carrier X)).preimage continuous_subtype_val
    have nJ : J.Nonempty := by
      obtain ⟨y,hy,hyB⟩ := hW
      exact ⟨⟨y,hBV hyB⟩,hy,hyB⟩
    obtain ⟨z,hz,hu⟩ := (dG.mono (iInter_subset U m)).inter_open_nonempty J oJ nJ
    exact ⟨z.val,hz,⟨z,hu,rfl⟩⟩
  obtain ⟨K,cK,hK⟩ := compact_fusion_full X E hE B H oH dH
  refine ⟨_,isCompact_univ_pi fun i=>(cK i).1,?_,
    reduces_product_compacts X E K (fun i=>(cK i).2),⟨K,rfl,cK⟩⟩
  intro y hy
  have h := hK hy
  let z : V := ⟨y,hBV h.1⟩
  have hz : z∈⋂ m,U m := mem_iInter.mpr fun m=>by
    obtain ⟨z',hz',eq⟩ := mem_iInter.mp h.2 m
    exact (Subtype.ext eq : z'=z) ▸ hz'
  exact hGA hz

/-- Printed Proposition 4.6.6 for the countable block: the actual
compact output is the product of compact carriers, also with arbitrary
Polish parameters in the local rectangle condition. -/
theorem printed_compact_rectangles_4_6_6
    (E : ∀ i, Chapter1.Relation (X i)) (hE : ∀ i,CompactRectangleProperty.{u} (E i)) :
    CompactRectanglePropertyOf.{w} (fun K=>
      Chapter1.Reduces (productRelation X E) (Chapter1.restrictRel (productRelation X E) K) ∧
      CompactProductCarrier X E K) :=
  (compactRectanglePropertyOf_iff_nonmeager _).mpr (compact_product_carriers_nonmeager X E hE)

#print axioms compact_fusion_full
#print axioms printed_compact_rectangles_4_6_6


section GeneralCountable
variable {I : Type w} [Countable I]
variable (Y : I→Type u) [∀ i,TopologicalSpace (Y i)] [∀ i,PolishSpace (Y i)]
  [∀ i,MeasurableSpace (Y i)] [∀ i,BorelSpace (Y i)] [∀ i,Nonempty (Y i)]

def indexedProductRelation (E : ∀ i,Chapter1.Relation (Y i)) : Chapter1.Relation (∀ i,Y i) :=
  fun x y=>∀ i,E i (x i) (y i)

def IndexedCompactProductCarrier (E : ∀ i,Chapter1.Relation (Y i)) (K : Set (∀ i,Y i)) : Prop :=
  ∃ C : ∀ i, Set (Y i), K=Set.pi univ C ∧
    ∀ i,IsCompact (C i) ∧ Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (C i))

private theorem reduces_indexed_product_compacts (E : ∀ i,Chapter1.Relation (Y i))
    (K : ∀ i,Set (Y i))
    (h : ∀ i,Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (K i))) :
    Chapter1.Reduces (indexedProductRelation Y E)
      (Chapter1.restrictRel (indexedProductRelation Y E) (Set.pi univ K)) := by
  choose f mf hf using h
  let F (x : ∀ i,Y i) : (Set.pi univ K : Set (∀ i,Y i)) :=
    ⟨fun i=>(f i (x i)).val,fun i _=>(f i (x i)).property⟩
  have mF : Measurable F := (measurable_pi_iff.mpr fun i=>
    measurable_subtype_coe.comp ((mf i).comp (measurable_pi_apply i))).subtype_mk
  exact ⟨F,mF,fun x y=>forall_congr' (fun i=>hf i (x i) (y i))⟩

/-- Arbitrary countable index, including finite and empty lists, by
padding with genuinely singleton factors before applying the sequence
theorem and unpadding the actual product of compact carriers. -/
theorem printed_compact_rectangles_countable_index_4_6_6
    (E : ∀ i, Chapter1.Relation (Y i)) (hE : ∀ i,CompactRectangleProperty.{u} (E i)) :
    CompactRectanglePropertyOf.{v} (fun K=>
      Chapter1.Reduces (indexedProductRelation Y E) (Chapter1.restrictRel (indexedProductRelation Y E) K) ∧
      IndexedCompactProductCarrier Y E K) := by
  apply (compactRectanglePropertyOf_iff_nonmeager _).mpr
  intro A mA nA
  let P : I⊕ℕ→Type u := Sum.elim Y (fun _=>PUnit)
  let EP (q : I⊕ℕ) : Chapter1.Relation (P q) :=
    match q with
    | .inl i => E i
    | .inr _ => fun _ _=>True
  let pTop (q : I⊕ℕ) : TopologicalSpace (P q) := by cases q <;> dsimp [P] <;> infer_instance
  let _ (q : I⊕ℕ) : MeasurableSpace (P q) := by cases q <;> dsimp [P] <;> infer_instance
  let _ (q : I⊕ℕ) : PolishSpace (P q) := by cases q <;> dsimp [P] <;> infer_instance
  let _ (q : I⊕ℕ) : BorelSpace (P q) := by cases q <;> dsimp [P] <;> infer_instance
  let _ (q : I⊕ℕ) : Nonempty (P q) := by cases q <;> dsimp [P] <;> infer_instance
  let _ : Denumerable (I⊕ℕ) := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
  let e : ℕ≃I⊕ℕ := (Denumerable.eqv (I⊕ℕ)).symm
  let Z (n : ℕ) := P (e n)
  let F (n : ℕ) := EP (e n)
  let re : (∀ n,Z n) ≃ₜ (∀ q,P q) := @Homeomorph.piCongrLeft ℕ (I⊕ℕ) P pTop e
  let _ : Unique (∀ n : ℕ,P (Sum.inr n)) := by
    change Unique (ℕ→(PUnit : Type u))
    infer_instance
  let drop : (∀ q,P q) ≃ₜ (∀ i,Y i) :=
    (@Homeomorph.sumPiEquivProdPi I ℕ P pTop).trans (Homeomorph.prodUnique _ _)
  have drop_eq (y : ∀ q,P q) (i : I) : drop y i=y (.inl i) := rfl
  let phi := re.trans drop
  have hF (n : ℕ) : CompactRectangleProperty.{u} (F n) := by
    change CompactRectangleProperty.{u} (EP (e n))
    cases hh : e n with
    | inl i => exact hE i
    | inr n =>
      apply (compactRectangleProperty_iff_nonmeager _).mpr
      intro S _ hS
      have live : S.Nonempty := by
        by_contra h
        exact hS (by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact IsMeagre.empty)
      obtain ⟨p,hp⟩ := live
      exact ⟨{p},isCompact_singleton,singleton_subset_iff.mpr hp,
        fun x=>⟨p,mem_singleton p⟩,measurable_const,fun _ _=>Iff.rfl⟩
  have mPre : MeasurableSet (phi ⁻¹' A) := phi.continuous.measurable mA
  have nPre : ¬IsMeagre (phi ⁻¹' A) := by
    intro hf
    have hb := hf.preimage_of_isOpenMap phi.symm.continuous phi.symm.isOpenMap
    have he : phi.symm ⁻¹' (phi ⁻¹' A)=A := by
      ext x
      change phi (phi.symm x)∈A ↔ x∈A
      rw [phi.apply_symm_apply]
    exact nA (he ▸ hb)
  obtain ⟨K,_,hK,_,C,hC,hFcomp⟩ := compact_product_carriers_nonmeager Z F hF (phi ⁻¹' A) mPre nPre
  let comp (q : I⊕ℕ) : Set (P q) := (Equiv.piCongrLeft (fun q=>Set (P q)) e) C q
  have reC (n : ℕ) : comp (e n)=C n := Equiv.piCongrLeft_apply_apply (fun q=>Set (P q)) e C n
  have hcomp : ∀ q,IsCompact (comp q) ∧ Chapter1.Reduces (EP q) (Chapter1.restrictRel (EP q) (comp q)) :=
    e.forall_congr_right.mp fun n=>by
      rw [reC]
      exact hFcomp n
  let C' (i : I) : Set (Y i) := comp (.inl i)
  have pred : ∀ i,IsCompact (C' i) ∧ Chapter1.Reduces (E i) (Chapter1.restrictRel (E i) (C' i)) :=
    fun i=>hcomp (.inl i)
  have hSub : Set.pi univ C' ⊆ A := by
    intro x hx
    let x' := drop.symm x
    have hPad (q : I⊕ℕ) : x' q ∈ comp q := by
      cases q with
      | inl i =>
        have eq : x' (.inl i)=x i := (drop_eq x' i).symm.trans (congrFun (drop.apply_symm_apply x) i)
        rw [eq]
        exact hx i (mem_univ i)
      | inr n =>
        obtain ⟨g,_,_⟩ := (hcomp (.inr n)).2
        let _ : Subsingleton (P (Sum.inr n)) := by change Subsingleton (PUnit : Type u); infer_instance
        exact (Subsingleton.elim (g (x' (.inr n))).val (x' (.inr n))) ▸ (g _).property
    let f := re.symm x'
    have hF : f∈Set.pi univ C := by
      intro n _
      have hh := hPad (e n)
      rw [show x' (e n)=f n from by
        have eq := congrFun (re.apply_symm_apply x') (e n)
        rw [show re (re.symm x') (e n)=f n from @Homeomorph.piCongrLeft_apply_apply ℕ (I⊕ℕ) P pTop e f n] at eq
        exact eq.symm,reC] at hh
      exact hh
    have hd : f∈K := by rwa [hC]
    have he := hK hd
    change phi f ∈ A at he
    simpa [phi,f,x'] using he
  exact ⟨_,isCompact_univ_pi fun i=>(pred i).1,hSub,
    reduces_indexed_product_compacts Y E C' (fun i=>(pred i).2),⟨C',rfl,pred⟩⟩

#print axioms printed_compact_rectangles_countable_index_4_6_6

omit [∀ i, Nonempty (Y i)] in
theorem printed_compact_rectangles_all_countable_4_6_6
    (E : ∀ i, Chapter1.Relation (Y i)) (hE : ∀ i,CompactRectangleProperty.{u} (E i)) :
    CompactRectanglePropertyOf.{v} (fun K=>
      Chapter1.Reduces (indexedProductRelation Y E) (Chapter1.restrictRel (indexedProductRelation Y E) K) ∧
      IndexedCompactProductCarrier Y E K) := by
  by_cases ne : ∀ i,Nonempty (Y i)
  · let _ : ∀ i,Nonempty (Y i) := ne
    exact printed_compact_rectangles_countable_index_4_6_6 Y E hE
  · apply (compactRectanglePropertyOf_iff_nonmeager _).mpr
    intro A _ hA
    obtain ⟨x,_⟩ := nonempty_of_not_isMeagre hA
    exact (ne (fun i=>⟨x i⟩)).elim

#print axioms printed_compact_rectangles_all_countable_4_6_6

end GeneralCountable

end
end InvariantsUniversality.Chapter4.CompactRectangles
