import IUEndMenuPrintedCorollary
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u v w z q

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable
noncomputable section

/-- Only the actual code operations, potentially measured in the table
parameter, are used in the finite-partition carrier and refinement. -/
structure PartitionCodeOps (Z : Type u) (B : Type v) [MeasurableSpace Z] [MeasurableSpace B] where
  zero : B
  one : B
  meet : Z×(B×B)→B
  join : Z×(B×B)→B
  mmeet : Measurable meet
  mjoin : Measurable join

variable {Z : Type u} {B : Type v} {K : Type w} {I : Type z}
variable [MeasurableSpace Z] [MeasurableSpace B]
variable [Countable K] [Countable I] (V : PartitionCodeOps Z B)

def partitionJoin (z : Z) : List B→B := List.foldr (fun b c=>V.join (z,(b,c))) V.zero
def partitionMeet (z : Z) : List B→B := List.foldr (fun b c=>V.meet (z,(b,c))) V.one

theorem partitionJoin_measurable {X : Type*} [MeasurableSpace X] (q : X→Z) (mq : Measurable q)
    {A : Type*} (f : A→X→B) (mf : ∀ i,Measurable (f i)) (L : List A) :
    Measurable (fun x=>partitionJoin V (q x) (L.map (fun i=>f i x))) := by
  induction L with
  | nil => exact measurable_const
  | cons a l ih =>
    exact V.mjoin.comp (mq.prodMk ((mf a).prodMk ih))

theorem partitionMeet_measurable {X : Type*} [MeasurableSpace X] (q : X→Z) (mq : Measurable q)
    {A : Type*} (f : A→X→B) (mf : ∀ i,Measurable (f i)) (L : List A) :
    Measurable (fun x=>partitionMeet V (q x) (L.map (fun i=>f i x))) := by
  induction L with
  | nil => exact measurable_const
  | cons a l ih =>
    exact V.mmeet.comp (mq.prodMk ((mf a).prodMk ih))

def partitionCovered (e : ℕ→K) (n : ℕ) (p : K→B) : Prop :=
  ∀ k, (∀ i : Fin n,k≠e i.val) → p k=V.zero

def partitionGloballyValid (e : ℕ→K) (z : Z) (p : K→B) : Prop :=
  (∀ x y,x≠y→V.meet (z,(p x,p y))=V.zero) ∧
  ∃ n,partitionCovered V e n p ∧
    partitionJoin V z (List.ofFn (fun i : Fin n=>p (e i.val)))=V.one

variable [MeasurableEq B]

theorem partitionCovered_measurable (e : ℕ→K) (n : ℕ) :
    MeasurableSet {p : K→B | partitionCovered V e n p} := by
  classical
  have h k : MeasurableSet {p : K→B | (∀ i : Fin n,k≠e i.val) → p k=V.zero} := by
    by_cases hk : ∀ i : Fin n,k≠e i.val
    · have eq : {p : K→B | (∀ i : Fin n,k≠e i.val) → p k=V.zero}={p | p k=V.zero} := by
        ext p
        exact ⟨fun h=>h hk,fun h _=>h⟩
      rw [eq]
      exact measurableSet_eq_fun (measurable_pi_apply k) (measurable_const : Measurable (fun _ : K→B=>V.zero))
    · simp [hk]
  convert MeasurableSet.iInter h using 1
  ext p
  simp only [partitionCovered,mem_ofPred_eq,mem_iInter]

theorem partitionGloballyValid_measurable (e : ℕ→K) :
    MeasurableSet {p : Z×(K→B) | partitionGloballyValid V e p.1 p.2} := by
  classical
  have hD (x y : K) : MeasurableSet {p : Z×(K→B) | x≠y→V.meet (p.1,(p.2 x,p.2 y))=V.zero} := by
    by_cases h : x≠y
    · have fm (k : K) : Measurable (fun p : Z×(K→B)=>p.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      have m := V.mmeet.comp (measurable_fst.prodMk ((fm x).prodMk (fm y)))
      have e' : {p : Z×(K→B) | x≠y→V.meet (p.1,(p.2 x,p.2 y))=V.zero}=
          {p | V.meet (p.1,(p.2 x,p.2 y))=V.zero} := by
        ext p; exact ⟨fun h' => h' h,fun h' _=>h'⟩
      rw [e']
      exact measurableSet_eq_fun m measurable_const
    · simp [h]
  have hC (n : ℕ) : MeasurableSet {p : Z×(K→B) |
      partitionCovered V e n p.2 ∧ partitionJoin V p.1 (List.ofFn (fun i : Fin n=>p.2 (e i.val)))=V.one} := by
    apply ((partitionCovered_measurable V e n).preimage measurable_snd).inter
    have m := partitionJoin_measurable V (Prod.fst : Z×(K→B)→Z) measurable_fst
      (fun i : Fin n=>fun p : Z×(K→B)=>p.2 (e i.val))
      (fun i=>(measurable_pi_apply (e i.val)).comp measurable_snd) (List.ofFn (fun i : Fin n=>i))
    have m' : Measurable (fun p : Z×(K→B)=>partitionJoin V p.1 (List.ofFn (fun i : Fin n=>p.2 (e i.val)))) := by
      simpa only [List.map_ofFn,Function.comp_def] using m
    exact measurableSet_eq_fun m' measurable_const
  convert (MeasurableSet.iInter fun x=>MeasurableSet.iInter (hD x)).inter (MeasurableSet.iUnion hC) using 1
  ext p
  simp only [partitionGloballyValid,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]

/-- Exact Borel first available finite bound. The empty branch has
default zero; actual finite labelled partitions never use that branch. -/
def partitionPickBound {X : Type*} (U : ℕ→Set X) (x : X) : ℕ :=
  if h : ∃ n,x∈U n then Nat.find h else 0

theorem partitionPickBound_measurable {X : Type*} [MeasurableSpace X]
    (U : ℕ→Set X) (hU : ∀ n,MeasurableSet (U n)) : Measurable (partitionPickBound U) := by
  apply measurable_to_countable'
  intro n
  have e : {x : X | partitionPickBound U x=n} =
      (U n \ ⋃ m : Fin n,U m.val) ∪ (if 0=n then (⋃ m,U m)ᶜ else ∅) := by
    ext x
    classical
    by_cases h : ∃ k,x∈U k
    · have hm : x∈⋃ k,U k := mem_iUnion.mpr h
      have notOther : x∉(if 0=n then (⋃ m,U m)ᶜ else ∅) := by
        split
        · exact fun h' => h' hm
        · exact notMem_empty x
      simp only [partitionPickBound,dite_eq_left h,mem_ofPred_eq,mem_union,mem_sdiff,mem_iUnion]
      rw [or_iff_left notOther,Nat.find_eq_iff]
      exact ⟨fun ⟨hn,hk⟩=>⟨hn,fun ⟨i,hi⟩=>hk i.val i.isLt hi⟩,
        fun ⟨hn,hk⟩=>⟨hn,fun i hi hn'=>hk ⟨⟨i,hi⟩,hn'⟩⟩⟩
    · have hn : x∉⋃ k,U k := fun hk=>h (mem_iUnion.mp hk)
      have hN : x∉U n := fun hx=>h ⟨n,hx⟩
      simp only [partitionPickBound,dite_eq_right h,mem_ofPred_eq,mem_union,mem_sdiff,hN,false_and,false_or]
      by_cases e₀ : 0=n
      · rw [ite_eq_left e₀]
        exact ⟨fun _=>hn,fun _=>e₀⟩
      · rw [ite_eq_right e₀]
        exact ⟨fun h=>(e₀ h).elim,fun h=>(notMem_empty x h).elim⟩
  change MeasurableSet {x : X | partitionPickBound U x=n}
  rw [e]
  exact (hU n |>.diff (MeasurableSet.iUnion fun k : Fin n=>hU k.val)).union
    (by split; exact (MeasurableSet.iUnion hU).compl; exact MeasurableSet.empty)

variable [Fintype I]

def partitionInputBoxes (e : ℕ→K) (n : ℕ) : Set (I→K→B) :=
  {p | ∀ i,partitionCovered V e n (p i)}

omit [Fintype I] in
theorem partitionInputBoxes_measurable (e : ℕ→K) (n : ℕ) :
    MeasurableSet (partitionInputBoxes (I:=I) V e n) := by
  have h := MeasurableSet.iInter fun i : I =>
    (partitionCovered_measurable V e n).preimage (measurable_pi_apply i)
  convert h using 1
  ext p
  simp only [partitionInputBoxes,mem_ofPred_eq,mem_iInter,mem_preimage]

/-- Literal finite common refinement. Nullary operations are included;
the empty meet is the whole unit. Repeated labels in the exhaustion
produce repeated equal cells, which Boolean join merges exactly. -/
def partitionLiftStage (e : ℕ→K) (n : ℕ) (op : (I→K)→K) (z : Z) (p : I→K→B) (k : K) : B :=
  let rows := (Finset.univ.filter (fun a : I→Fin n=>op (fun i=>e (a i).val)=k)).toList
  partitionJoin V z (rows.map (fun a=>partitionMeet V z
    (Finset.univ.toList.map (fun i : I=>p i (e (a i).val)))))

omit [Countable K] [Countable I] [MeasurableEq B] in
theorem partitionLiftStage_measurable (e : ℕ→K) (n : ℕ) (op : (I→K)→K) (k : K) :
    Measurable (fun p : Z×(I→K→B)=>partitionLiftStage V e n op p.1 p.2 k) := by
  apply partitionJoin_measurable V Prod.fst measurable_fst
  intro a
  exact partitionMeet_measurable V Prod.fst measurable_fst
    (fun i (p : Z×(I→K→B))=>p.2 i (e (a i).val))
    (fun i=>(measurable_pi_apply (e (a i).val)).comp ((measurable_pi_apply i).comp measurable_snd)) _

def partitionLift (e : ℕ→K) (op : (I→K)→K) (z : Z) (p : I→K→B) : K→B :=
  partitionLiftStage V e (partitionPickBound (partitionInputBoxes V e) p) op z p

theorem partitionLift_measurable (e : ℕ→K) (op : (I→K)→K) :
    Measurable (fun p : Z×(I→K→B)=>partitionLift V e op p.1 p.2) := by
  apply measurable_pi_iff.2
  intro k
  let N := fun p : Z×(I→K→B)=>partitionPickBound (partitionInputBoxes V e) p.2
  have mN : Measurable N := (partitionPickBound_measurable _ (partitionInputBoxes_measurable V e)).comp measurable_snd
  intro U hU
  have e' : (fun p : Z×(I→K→B)=>partitionLift V e op p.1 p.2 k) ⁻¹' U =
      ⋃ n, (N ⁻¹' {n}) ∩ (fun p : Z×(I→K→B)=>partitionLiftStage V e n op p.1 p.2 k) ⁻¹' U := by
    ext p
    simp only [partitionLift,mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    refine ⟨fun h=>⟨N p,rfl,h⟩,?_⟩
    rintro ⟨n,h,hu⟩
    change partitionLiftStage V e (N p) op p.1 p.2 k∈U
    rwa [h]
  rw [e']
  exact MeasurableSet.iUnion fun n=>(mN (measurableSet_singleton n)).inter
    (partitionLiftStage_measurable V e n op k hU)

#print axioms partitionGloballyValid_measurable
#print axioms partitionLift_measurable

end
end InvariantsUniversality.MarkedTable


open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable
noncomputable section
set_option linter.unusedSectionVars false

variable {Z : Type u} {B : Type v} {K : Type w} {I : Type z} {Ω : Type q}
variable [MeasurableSpace Z] [MeasurableSpace B] [MeasurableEq B]
variable [Countable K] [Countable I] (V : PartitionCodeOps Z B)

/-- A faithful representation of the actual Boolean code in its
original two-region carrier. Nothing here selects an abstract
point of an algebra or identifies unequal codes. -/
structure PartitionCodeSemantics where
  read : Z→B→Set Ω
  injective_read : ∀ z,Injective (read z)
  read_zero : ∀ z,read z V.zero=∅
  read_one : ∀ z,read z V.one=univ
  read_meet : ∀ z x y,read z (V.meet (z,(x,y)))=read z x ∩ read z y
  read_join : ∀ z x y,read z (V.join (z,(x,y)))=read z x ∪ read z y

variable (R : PartitionCodeSemantics (Ω:=Ω) V)

theorem partitionJoin_spec (z : Z) (L : List B) (x : Ω) :
    x∈R.read z (partitionJoin V z L) ↔ ∃ c∈L,x∈R.read z c := by
  induction L with
  | nil =>
    change x∈R.read z V.zero ↔ _
    simp [R.read_zero]
  | cons a l ih =>
    change x∈R.read z (V.join (z,(a,partitionJoin V z l))) ↔ _
    rw [R.read_join,mem_union,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨c,hc,hm⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨c,Or.inr hc,hm⟩
    · rintro ⟨c,rfl|hc,hm⟩
      · exact Or.inl hm
      · exact Or.inr ⟨c,hc,hm⟩

theorem partitionMeet_spec (z : Z) (L : List B) (x : Ω) :
    x∈R.read z (partitionMeet V z L) ↔ ∀ c∈L,x∈R.read z c := by
  induction L with
  | nil =>
    change x∈R.read z V.one ↔ _
    simp [R.read_one]
  | cons a l ih =>
    change x∈R.read z (V.meet (z,(a,partitionMeet V z l))) ↔ _
    rw [R.read_meet,mem_inter_iff,ih]
    simp only [List.mem_cons]
    exact ⟨fun ⟨ha,hl⟩ c hc=>hc.elim (fun h=>h.symm ▸ ha) (hl c),
      fun h=>⟨h a (Or.inl rfl),fun c hc=>h c (Or.inr hc)⟩⟩

theorem partitionCovered_mono (e : ℕ→K) {m n : ℕ} (hmn : m≤n) {p : K→B}
    (hp : partitionCovered V e m p) : partitionCovered V e n p := by
  intro k hk
  apply hp k
  intro i
  exact hk ⟨i.val,i.isLt.trans_le hmn⟩

theorem partition_valid_color (e : ℕ→K) {z : Z} {p : K→B}
    (hp : partitionGloballyValid V e z p) (x : Ω) :
    ∃! k,x∈R.read z (p k) := by
  obtain ⟨n,_,hOne⟩ := hp.2
  have h : x∈R.read z (partitionJoin V z (List.ofFn (fun i : Fin n=>p (e i.val)))) := by
    rw [hOne,R.read_one]
    exact mem_univ _
  obtain ⟨c,hc,hcx⟩ := (partitionJoin_spec V R _ _ _).mp h
  obtain ⟨i,hi⟩ := List.mem_ofFn.1 hc
  have hroot : x∈R.read z (p (e i.val)) := by rw [hi]; exact hcx
  refine ⟨e i.val,hroot,?_⟩
  intro k hk
  by_contra hne
  have hx : x∈R.read z (V.meet (z,(p k,p (e i.val)))) := by rw [R.read_meet]; exact ⟨hk,hroot⟩
  rw [hp.1 _ _ hne,R.read_zero] at hx
  exact hx

theorem partitionLiftStage_spec [Fintype I] (e : ℕ→K) (n : ℕ) (op : (I→K)→K)
    (z : Z) (p : I→K→B) (k : K) (x : Ω) :
    x∈R.read z (partitionLiftStage V e n op z p k) ↔
      ∃ a : I→Fin n,op (fun i=>e (a i).val)=k ∧ ∀ i,x∈R.read z (p i (e (a i).val)) := by
  unfold partitionLiftStage
  rw [partitionJoin_spec]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨a,ha,eq⟩ := List.mem_map.1 hb
    have h' : op (fun i=>e (a i).val)=k := (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2
    refine ⟨a,h',fun i=>?_⟩
    rw [←eq,partitionMeet_spec] at h
    exact h _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i)))
  · rintro ⟨a,hk,h⟩
    refine ⟨_,List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a,hk⟩)),?_⟩
    rw [partitionMeet_spec]
    rintro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hb
    exact h i

theorem partitionLift_color [Fintype I] (e : ℕ→K) (op : (I→K)→K)
    {z : Z} {p : I→K→B} (hp : ∀ i,partitionGloballyValid V e z (p i))
    (x : Ω) (colors : I→K) (hc : ∀ i,x∈R.read z (p i (colors i))) (k : K) :
    x∈R.read z (partitionLift V e op z p k) ↔ op colors=k := by
  classical
  choose n hcov htotal using fun i=> (hp i).2
  have hB : ∃ n,p∈partitionInputBoxes V e n := by
    refine ⟨Finset.univ.sup n,?_⟩
    intro i
    exact partitionCovered_mono V e (Finset.le_sup (f:=n) (Finset.mem_univ i)) (hcov i)
  let M := partitionPickBound (partitionInputBoxes V e) p
  have hM : p∈partitionInputBoxes V e M := by
    unfold M partitionPickBound
    rw [dite_eq_left hB]
    exact Nat.find_spec hB
  change x∈R.read z (partitionLiftStage V e M op z p k) ↔ _
  rw [partitionLiftStage_spec V R]
  constructor
  · rintro ⟨a,ha,h⟩
    have e₀ : (fun i=>e (a i).val)=colors := by
      funext i
      by_contra hn
      have ht : x∈R.read z (V.meet (z,(p i (e (a i).val),p i (colors i)))) := by
        rw [R.read_meet]
        exact ⟨h i,hc i⟩
      rw [(hp i).1 _ _ hn,R.read_zero] at ht
      exact ht
    exact e₀ ▸ ha
  · intro h
    have exists_e (i : I) : ∃ v : Fin M,e v.val=colors i := by
      by_contra hNone
      have hzero : p i (colors i)=V.zero := (hM i) _ (fun v e' =>hNone ⟨v,e'.symm⟩)
      have hc' := hc i
      rw [hzero,R.read_zero] at hc'
      exact hc'
    choose a ha using exists_e
    exact ⟨a,by simpa only [ha] using h,by simpa only [ha] using hc⟩

#print axioms partitionLift_color

end
end InvariantsUniversality.MarkedTable


open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable
noncomputable section
set_option linter.unusedSectionVars false
variable {Z : Type u} {B : Type v} {K : Type w} {I : Type z} {Ω : Type q}
variable [MeasurableSpace Z] [MeasurableSpace B] [MeasurableEq B]
variable [Countable K] [Countable I] (V : PartitionCodeOps Z B)
variable (R : PartitionCodeSemantics (Ω:=Ω) V)

abbrev PartitionArrays (e : ℕ→K) (z : Z) := {p : K→B // partitionGloballyValid V e z p}

theorem standardBorel_partitionArrays [StandardBorelSpace B] (e : ℕ→K) (z : Z) :
    StandardBorelSpace (PartitionArrays V e z) :=
  MeasurableSet.standardBorel
    ((measurable_const.prodMk measurable_id) (partitionGloballyValid_measurable V e))

theorem partition_exists_bound_for_finite_labels (e : ℕ→K) (he : Surjective e)
    {F : Set K} (hF : F.Finite) : ∃ n,∀ k∈F,∃ i : Fin n,e i.val=k := by
  classical
  choose idx eq using he
  refine ⟨(hF.toFinset.sup idx)+1,?_⟩
  intro k hk
  exact ⟨⟨idx k,Nat.lt_succ_of_le (Finset.le_sup (f:=idx) (hF.mem_toFinset.mpr hk))⟩,eq k⟩

theorem partition_valid_of_read_fibers (e : ℕ→K) (he : Surjective e) (z : Z)
    (p : K→B) (f : Ω→K) (hf : (range f).Finite)
    (hr : ∀ k,R.read z (p k)={x | f x=k}) : partitionGloballyValid V e z p := by
  obtain ⟨n,hn⟩ := partition_exists_bound_for_finite_labels e he hf
  refine ⟨?_,n,?_,?_⟩
  · intro a b hne
    apply R.injective_read z
    rw [R.read_meet,hr,hr,R.read_zero]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h=>hne (h.1.symm.trans h.2))
  · intro k hNot
    apply R.injective_read z
    rw [hr,R.read_zero]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx=>by
      obtain ⟨i,hi⟩ := hn k ⟨x,hx⟩
      exact hNot i hi.symm)
  · apply R.injective_read z
    rw [R.read_one]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hn (f x) (mem_range_self x)
    apply (partitionJoin_spec V R _ _ _).2
    refine ⟨p (e i.val),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    rw [hr,hi]
    exact rfl

theorem partition_read_finiteRange (e : ℕ→K) (z : Z) (p : PartitionArrays V e z)
    (f : Ω→K) (hf : ∀ x,x∈R.read z (p.val (f x))) : (range f).Finite := by
  obtain ⟨n,hn,_⟩ := p.property.2
  apply (finite_range (fun i : Fin n=>e i.val)).subset
  rintro _ ⟨x,rfl⟩
  by_contra h
  have hz : p.val (f x)=V.zero := hn _
    (fun i eq=>h ⟨i,eq.symm⟩)
  have hh := hf x
  rw [hz,R.read_zero] at hh
  exact hh

def partitionRead (e : ℕ→K) (z : Z) (p : PartitionArrays V e z) (x : Ω) : K :=
  (partition_valid_color V R e p.property x).exists.choose

theorem partitionRead_mem (e : ℕ→K) (z : Z) (p : PartitionArrays V e z) (x : Ω) :
    x∈R.read z (p.val (partitionRead V R e z p x)) :=
  (partition_valid_color V R e p.property x).exists.choose_spec

theorem partitionRead_iff (e : ℕ→K) (z : Z) (p : PartitionArrays V e z) (x : Ω) (k : K) :
    x∈R.read z (p.val k) ↔ partitionRead V R e z p x=k := by
  constructor
  · intro h
    suffices ∀ a b,x∈R.read z (p.val a)→x∈R.read z (p.val b)→a=b from
      this _ _ (partitionRead_mem V R e z p x) h
    intro a b ha hb
    by_contra ne
    have no : x∈R.read z (V.meet (z,(p.val a,p.val b))) := by rw [R.read_meet];exact ⟨ha,hb⟩
    rw [p.property.1 _ _ ne,R.read_zero] at no
    exact no
  · rintro rfl
    exact partitionRead_mem V R e z p x

theorem partitionRead_injective (e : ℕ→K) (z : Z) :
    Injective (partitionRead V R e z) := by
  intro p q h
  apply Subtype.ext
  funext k
  apply R.injective_read z
  ext x
  rw [partitionRead_iff,partitionRead_iff,h]

/-- The Borel carrier is exactly the finite-range displayed value
functions with original Boolean fibers, not a larger completion. -/
theorem partitionRead_range_iff (e : ℕ→K) (he : Surjective e) (z : Z) (f : Ω→K) :
    f∈range (partitionRead V R e z) ↔
      (range f).Finite ∧ ∀ k,{x | f x=k}∈range (R.read z) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨partition_read_finiteRange V R e z p _ (partitionRead_mem V R e z p),
      fun k=>⟨p.val k,Set.ext (fun x=>partitionRead_iff V R e z p x k)⟩⟩
  · rintro ⟨hf,hr⟩
    choose p hp using hr
    let q : PartitionArrays V e z := ⟨p,partition_valid_of_read_fibers V R e he z p f hf hp⟩
    refine ⟨q,funext fun x=>?_⟩
    apply (partitionRead_iff V R e z q x (f x)).1
    change x∈R.read z (p (f x))
    rw [hp]
    exact rfl

include R in
theorem partitionLift_valid [Fintype I] (e : ℕ→K) (he : Surjective e) (op : (I→K)→K)
    (z : Z) (p : I→PartitionArrays V e z) :
    partitionGloballyValid V e z (partitionLift V e op z (fun i=>(p i).val)) := by
  let f (x : Ω) := op (fun i=>partitionRead V R e z (p i) x)
  have hFinite (i : I) := partition_read_finiteRange V R e z (p i) _ (partitionRead_mem V R e z (p i))
  let All := fun x i=>partitionRead V R e z (p i) x
  have fA : (range All).Finite := (Set.Finite.pi' hFinite).subset
    (show range All ⊆ {a | ∀ i,a i∈range (partitionRead V R e z (p i))} from
      by
        intro a ha i
        obtain ⟨x,hx⟩ := ha
        exact ⟨x,congrFun hx i⟩)
  have hf : (range f).Finite := by
    apply (fA.image op).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨All x,mem_range_self x,rfl⟩
  exact partition_valid_of_read_fibers V R e he z _ f hf
    (fun k=>Set.ext fun x=>partitionLift_color V R e op (fun i=>(p i).property) x
      (fun i=>partitionRead V R e z (p i) x) (fun i=>partitionRead_mem V R e z (p i) x) k)

include R in
def partitionOperation [Fintype I] (e : ℕ→K) (he : Surjective e) (op : (I→K)→K)
    (z : Z) (p : I→PartitionArrays V e z) : PartitionArrays V e z :=
  ⟨partitionLift V e op z (fun i=>(p i).val),partitionLift_valid V R e he op z p⟩

theorem partitionOperation_read [Fintype I] (e : ℕ→K) (he : Surjective e) (op : (I→K)→K)
    (z : Z) (p : I→PartitionArrays V e z) (x : Ω) :
    partitionRead V R e z (partitionOperation V R e he op z p) x=
      op (fun i=>partitionRead V R e z (p i) x) :=
  (partitionRead_iff V R e z _ x _).1
    ((partitionLift_color V R e op (fun i=>(p i).property) x _ (fun i=>partitionRead_mem V R e z (p i) x) _).2 rfl)

theorem partitionOperation_measurable [Fintype I] (e : ℕ→K) (he : Surjective e) (op : (I→K)→K)
    (z : Z) : Measurable (partitionOperation V R e he op z) := by
  have m : Measurable (fun p : I→PartitionArrays V e z=> (fun i=>(p i).val)) :=
    measurable_pi_iff.2 fun i=>measurable_subtype_coe.comp (measurable_pi_apply i)
  exact ((partitionLift_measurable V e op).comp (measurable_const.prodMk m)).subtype_mk

#print axioms standardBorel_partitionArrays
#print axioms partitionRead_range_iff
#print axioms partitionOperation_read
#print axioms partitionOperation_measurable

end
end InvariantsUniversality.MarkedTable
