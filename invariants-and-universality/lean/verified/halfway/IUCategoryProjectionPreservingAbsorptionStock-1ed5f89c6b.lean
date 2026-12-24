import IUAnalyticBairePullback
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Compactness.Lindelof

namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000

private theorem residual_has_gdelta {X : Type*} [TopologicalSpace X]
    {E : Set X} (hE : E ∈ residual X) :
    ∃ D : Set X, D ∈ residual X ∧ IsGδ D ∧ D ⊆ E := by
  obtain ⟨A,hA,hd,hc,hsub⟩ := mem_residual_iff.mp hE
  exact ⟨⋂₀ A,mem_residual_iff.mpr ⟨A,hA,hd,hc,subset_rfl⟩,
    IsGδ.sInter (fun U hU=>(hA U hU).isGδ) hc,hsub⟩

def restriction {W X : Type*} (p : W→X) (D : Set X) :
    (p ⁻¹' D)→D := fun w=>⟨p w,w.2⟩

/-- A continuous Polish map becomes open over a residual G-delta
part of its target. No claim is made that this part is the image
if the original map was not onto, or that the source restriction
is residual unless the original map preserves the category ideal. -/
theorem exists_residual_open_restriction {W X : Type*}
    [TopologicalSpace W] [PolishSpace W] [TopologicalSpace X] [PolishSpace X]
    (p : W→X) (hp : Continuous p) :
    ∃ D : Set X, D ∈ residual X ∧ IsGδ D ∧ IsOpenMap (restriction p D) := by
  let I := countableBasis W
  have hc : Countable I := countable_countableBasis W
  have hi := isBasis_countableBasis W
  have bp (U : I) : BaireMeasurableSet (p '' (U : Set W)) :=
    AnalyticBaire.analytic_baire (hi.isOpen U.2 |>.analyticSet_image hp)
  choose V hV heq using fun U=> (bp U).residualEq_isOpen
  let E : Set X := ⋂ U : I,{x | x ∈ p '' (U : Set W) ↔ x ∈ V U}
  have hE : E ∈ residual X := countable_iInter_mem.mpr (fun U=>Filter.eventuallyEqSet_iff.mp (heq U))
  obtain ⟨D,hDr,hD,hDE⟩ := residual_has_gdelta hE
  refine ⟨D,hDr,hD,?_⟩
  intro A hA
  obtain ⟨B,hB,eB⟩ := isOpen_induced_iff.mp hA
  let Q : Set D := ⋃ U : {U : I // (U.1 : Set W) ⊆ B}, (Subtype.val : D→X) ⁻¹' V U.1
  have hQ : IsOpen Q := isOpen_iUnion (fun U=>(hV U.1).preimage continuous_subtype_val)
  convert hQ using 1
  ext x
  constructor
  · rintro ⟨w,hw,hx⟩
    have hwB : (w : W) ∈ B := by
      change w ∈ (Subtype.val : (p ⁻¹' D)→W) ⁻¹' B
      rwa [eB]
    obtain ⟨U,hUI,hwU,hUB⟩ := hi.exists_subset_of_mem_open hwB hB
    let i : I := ⟨U,hUI⟩
    refine mem_iUnion.mpr ⟨⟨i,hUB⟩,?_⟩
    have hx' : p (w : W)=(x : X) := congrArg Subtype.val hx
    exact (mem_iInter.mp (hDE x.2) i).mp ⟨w,hwU,hx'⟩
  · intro hx
    obtain ⟨i,hiX⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw,hwX⟩ := (mem_iInter.mp (hDE x.2) i.1).mpr hiX
    have hD' : p w∈D := hwX.symm ▸ x.2
    refine ⟨⟨w,hD'⟩,?_,Subtype.ext hwX⟩
    rw [←eB]
    exact i.2 hw

#print axioms exists_residual_open_restriction
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace PiNat
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 750000

def enumerateAllowed (s : Set ℕ) (hs : s.Infinite) : ℕ ≃o s :=
  @Nat.Subtype.orderIsoOfNat s hs.to_subtype

/-- Enumeration in increasing order uses only finitely many membership
decisions for any fixed output. This is the direction of continuity
needed for a family of actual branching trees. -/
theorem enumerateAllowed_eq_of_agree_through {s t : Set ℕ} (hs : s.Infinite) (ht : t.Infinite)
    (n : ℕ) (H : ∀ i ≤ (enumerateAllowed s hs n).1, i∈s ↔ i∈t) :
    (enumerateAllowed s hs n).1=(enumerateAllowed t ht n).1 := by
  let e := enumerateAllowed s hs
  let f := enumerateAllowed t ht
  have step {A B : Set ℕ} (a : ℕ ≃o A) (b : ℕ ≃o B)
      (Hab : ∀ j ≤ n,(a j).1∈B) : (b n).1≤(a n).1 := by
    let j' (j : ℕ) : ℕ := if h : j≤n then b.symm ⟨(a j).1,Hab j h⟩ else 0
    have hm : StrictMonoOn j' (Iic n) := by
      intro i hi j hj hij
      change i≤n at hi
      change j≤n at hj
      simp only [j',dite_eq_left hi,dite_eq_left hj,b.symm.lt_iff_lt]
      exact a.strictMono hij
    have hh := hm.Iic_id_le n le_rfl
    have hf : b n ≤ b (j' n) := b.monotone hh
    simp only [j',dite_eq_left (le_rfl : n≤n), b.apply_symm_apply] at hf
    exact hf
  have ef : (f n).1 ≤ (e n).1 := step e f (fun j hj=>
    (H _ (e.monotone hj)).mp (e j).2)
  exact le_antisymm (step f e (fun j hj=>(H _ ((show (f j).1≤(f n).1 from f.monotone hj).trans ef)).mpr (f j).2)) ef

def allowedIndex (s : Set ℕ) (hs : s.Infinite) (i : ℕ) : ℕ :=
  if h : i∈s then (enumerateAllowed s hs).symm ⟨i,h⟩ else 0

theorem allowedIndex_enum {s : Set ℕ} (hs : s.Infinite) (n : ℕ) :
    allowedIndex s hs (enumerateAllowed s hs n).1=n := by
  simp [allowedIndex,(enumerateAllowed s hs n).2]

theorem enum_allowedIndex {s : Set ℕ} (hs : s.Infinite) {i : ℕ} (hi : i∈s) :
    (enumerateAllowed s hs (allowedIndex s hs i)).1=i := by
  simp [allowedIndex,hi]

theorem continuous_enum_allowed {X : Type*} [TopologicalSpace X]
    (S : X→Set ℕ) (hInf : ∀ x,(S x).Infinite)
    (hCl : ∀ i,IsClopen {x | i∈S x}) (n : ℕ) :
    Continuous (fun x=>(enumerateAllowed (S x) (hInf x) n).1) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let m := (enumerateAllowed (S x) (hInf x) n).1
  apply (continuousAt_const : ContinuousAt (fun _ : X=>m) x).congr_of_eventuallyEq
  have hLoc (i : Fin (m+1)) : {z | i.val∈S x ↔ i.val∈S z} ∈ 𝓝 x := by
    by_cases hi : i.val∈S x
    · simpa [hi] using (hCl i.val).isOpen.mem_nhds hi
    · have hh : {z | i.val∈S z}ᶜ ∈ 𝓝 x := (hCl i.val).isClosed.isOpen_compl.mem_nhds hi
      exact mem_of_superset hh (fun _ hz=>⟨fun h=>(hi h).elim,fun h=>(hz h).elim⟩)
  have hF : (⋂ i : Fin (m+1),{z | i.val∈S x ↔ i.val∈S z}) ∈ 𝓝 x :=
    iInter_mem.mpr hLoc
  filter_upwards [hF] with z hz
  exact (enumerateAllowed_eq_of_agree_through _ _ _ (fun i hi=>
    mem_iInter.mp hz ⟨i,Nat.lt_succ_of_le hi⟩)).symm

theorem continuous_index_allowed {X : Type*} [TopologicalSpace X]
    (S : X→Set ℕ) (hInf : ∀ x,(S x).Infinite)
    (hCl : ∀ i,IsClopen {x | i∈S x}) (i : ℕ) :
    Continuous (fun x=>allowedIndex (S x) (hInf x) i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hi : i ∈ S x
  · let n := allowedIndex (S x) (hInf x) i
    apply (continuousAt_const : ContinuousAt (fun _ : X=>n) x).congr_of_eventuallyEq
    have h : (enumerateAllowed (S x) (hInf x) n).1=i := enum_allowedIndex _ hi
    have E : {z | (enumerateAllowed (S z) (hInf z) n).1=i} ∈ 𝓝 x := by
      exact ((isOpen_discrete ({i} : Set ℕ)).preimage
        (continuous_enum_allowed S hInf hCl n)).mem_nhds h
    filter_upwards [E] with z hz
    rw [←hz]
    exact allowedIndex_enum _ _
  · apply (continuousAt_const : ContinuousAt (fun _ : X=>(0:ℕ)) x).congr_of_eventuallyEq
    have E : ({z | i∈S z}ᶜ : Set X) ∈ 𝓝 x := (hCl i).isClosed.isOpen_compl.mem_nhds hi
    filter_upwards [E] with z hz
    exact dite_eq_right hz

#print axioms enumerateAllowed_eq_of_agree_through
#print axioms continuous_enum_allowed
#print axioms continuous_index_allowed
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace PiNat
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 750000

structure ClopenFiberTree (X : Type*) [TopologicalSpace X] where
  has : X→List ℕ→Prop
  root : ∀ x,has x []
  children : ∀ x l,has x l → {j : ℕ | has x (j::l)}.Infinite
  clopen : ∀ l,IsClopen {x | has x l}

namespace ClopenFiberTree
variable {X : Type*} [TopologicalSpace X] (T : ClopenFiberTree X)

abbrev Body := {p : X × (ℕ→ℕ) // ∀ n,T.has p.1 (PiNat.res p.2 n)}

def options (x : X) (l : List ℕ) : Set ℕ := {j | ¬T.has x l ∨ T.has x (j::l)}

theorem options_infinite (x : X) (l : List ℕ) : (T.options x l).Infinite := by
  by_cases h : T.has x l
  · exact (T.children x l h).mono (fun _ hj=>Or.inr hj)
  · have e : T.options x l=univ := eq_univ_iff_forall.mpr (fun _=>Or.inl h)
    rw [e]
    exact infinite_univ

theorem options_clopen (l : List ℕ) (j : ℕ) : IsClopen {x | j∈T.options x l} :=
  (T.clopen l).compl.union (T.clopen (j::l))

def next (x : X) (l : List ℕ) (n : ℕ) : ℕ :=
  (enumerateAllowed (T.options x l) (T.options_infinite x l) n).1

def prev (x : X) (l : List ℕ) (j : ℕ) : ℕ :=
  allowedIndex (T.options x l) (T.options_infinite x l) j

theorem prev_next (x : X) (l : List ℕ) (n : ℕ) :
    T.prev x l (T.next x l n)=n := allowedIndex_enum _ _

theorem next_prev (x : X) (l : List ℕ) (j : ℕ) (h : T.has x (j::l)) :
    T.next x l (T.prev x l j)=j := enum_allowedIndex _ (Or.inr h)

theorem next_good (x : X) (l : List ℕ) (n : ℕ) (h : T.has x l) :
    T.has x (T.next x l n::l) :=
  ((enumerateAllowed _ (T.options_infinite x l) n).2 : ¬T.has x l ∨
    T.has x (T.next x l n::l)).resolve_left (not_not_intro h)

def trace (T : ClopenFiberTree X) (x : X) (a : ℕ→ℕ) : ℕ→List ℕ
  | 0 => []
  | n+1 => T.next x (trace T x a n) (a n) :: trace T x a n

def tape (x : X) (a : ℕ→ℕ) (n : ℕ) : ℕ := T.next x (T.trace x a n) (a n)

theorem tape_res (x : X) (a : ℕ→ℕ) (n : ℕ) :
    PiNat.res (T.tape x a) n = T.trace x a n := by
  induction n with
  | zero => rfl
  | succ n hn => rw [PiNat.res_succ,hn]; rfl

theorem trace_good (x : X) (a : ℕ→ℕ) (n : ℕ) : T.has x (T.trace x a n) := by
  induction n with
  | zero => exact T.root x
  | succ n h => exact T.next_good x _ _ h

def read (b : T.Body) (n : ℕ) : ℕ :=
  T.prev b.1.1 (PiNat.res b.1.2 n) (b.1.2 n)

def write (p : X×(ℕ→ℕ)) : T.Body :=
  ⟨(p.1,T.tape p.1 p.2),fun n=>by
    change T.has p.1 (PiNat.res (T.tape p.1 p.2) n)
    rw [T.tape_res]
    exact T.trace_good p.1 p.2 n⟩

theorem read_write (p : X×(ℕ→ℕ)) : T.read (T.write p)=p.2 := by
  funext n
  change T.prev p.1 (PiNat.res (T.tape p.1 p.2) n) (T.tape p.1 p.2 n)=p.2 n
  rw [T.tape_res]
  exact T.prev_next _ _ _

theorem trace_read (b : T.Body) (n : ℕ) :
    T.trace b.1.1 (T.read b) n = PiNat.res b.1.2 n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [trace,hn,PiNat.res_succ]
    have h := b.2 (n+1)
    rw [PiNat.res_succ] at h
    rw [show T.read b n=T.prev b.1.1 (PiNat.res b.1.2 n) (b.1.2 n) from rfl]
    rw [T.next_prev _ _ _ h]

theorem tape_read (b : T.Body) : T.tape b.1.1 (T.read b)=b.1.2 := by
  funext n
  change T.next b.1.1 (T.trace b.1.1 (T.read b) n) (T.read b n)=b.1.2 n
  rw [T.trace_read]
  have h := b.2 (n+1)
  rw [PiNat.res_succ] at h
  exact T.next_prev _ _ _ h

local instance : TopologicalSpace (List ℕ) := ⊥
local instance : DiscreteTopology (List ℕ) := ⟨rfl⟩

private theorem continuous_res' (n : ℕ) : Continuous (fun b : ℕ→ℕ=>PiNat.res b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    simp only [PiNat.res_succ]
    exact (continuous_of_discreteTopology : Continuous (fun p : ℕ×List ℕ=>p.1::p.2)).comp
      ((continuous_apply n).prodMk hn)

theorem continuous_next : Continuous (fun p : X×(List ℕ×ℕ)=>T.next p.1 p.2.1 p.2.2) :=
  continuous_prod_of_discrete_right.mpr (fun p=>
    continuous_enum_allowed (T.options · p.1) (T.options_infinite · p.1) (T.options_clopen p.1) p.2)

theorem continuous_prev : Continuous (fun p : X×(List ℕ×ℕ)=>T.prev p.1 p.2.1 p.2.2) :=
  continuous_prod_of_discrete_right.mpr (fun p=>
    continuous_index_allowed (T.options · p.1) (T.options_infinite · p.1) (T.options_clopen p.1) p.2)

private theorem continuous_trace (n : ℕ) : Continuous (fun p : X×(ℕ→ℕ)=>T.trace p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    simp only [trace]
    have h := T.continuous_next.comp
      (continuous_fst.prodMk (hn.prodMk ((continuous_apply n).comp continuous_snd)))
    exact (continuous_of_discreteTopology : Continuous (fun p : ℕ×List ℕ=>p.1::p.2)).comp
      (h.prodMk hn)

theorem continuous_write : Continuous T.write := by
  apply Continuous.subtype_mk
  apply continuous_fst.prodMk
  apply continuous_pi
  intro n
  exact T.continuous_next.comp (continuous_fst.prodMk
    ((T.continuous_trace n).prodMk ((continuous_apply n).comp continuous_snd)))

theorem continuous_read : Continuous T.read := by
  apply continuous_pi
  intro n
  exact T.continuous_prev.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    (((continuous_res' n).comp (continuous_snd.comp continuous_subtype_val)).prodMk
      ((continuous_apply n).comp (continuous_snd.comp continuous_subtype_val))))

/-- Countably branching clopen trees with no finite live splitting
become a product with Baire space, over the very same base point. -/
def homeomorphBody : X×(ℕ→ℕ) ≃ₜ T.Body where
  toFun := T.write
  invFun b := (b.1.1,T.read b)
  left_inv p := Prod.ext rfl (T.read_write p)
  right_inv b := Subtype.ext (Prod.ext rfl (T.tape_read b))
  continuous_toFun := T.continuous_write
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk T.continuous_read

theorem homeomorphBody_fst (p : X×(ℕ→ℕ)) : (T.homeomorphBody p).1.1=p.1 := rfl

#print axioms homeomorphBody
end ClopenFiberTree
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace PiNat
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 920000

local instance : TopologicalSpace (List ℕ) := ⊥
local instance : DiscreteTopology (List ℕ) := ⟨rfl⟩

private theorem continuous_prefix (n : ℕ) : Continuous (fun b : ℕ→ℕ=>PiNat.res b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    simp only [PiNat.res_succ]
    exact (continuous_of_discreteTopology : Continuous (fun p : ℕ×List ℕ=>p.1::p.2)).comp
      ((continuous_apply n).prodMk hn)

private theorem prefix_map (f : ℕ→ℕ) (b : ℕ→ℕ) (n : ℕ) :
    (PiNat.res b n).map f = PiNat.res (f ∘ b) n := by
  induction n with
  | zero => rfl
  | succ n hn => simp [PiNat.res_succ,List.map_cons,hn]

private theorem tendsto_of_prefix {b : ℕ→ℕ} {v : ℕ→ℕ→ℕ}
    (h : ∀ n,PiNat.res (v n) n=PiNat.res b n) : Tendsto v atTop (𝓝 b) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact (PiNat.res_eq_res.mp (h n) (lt_of_lt_of_le (Nat.lt_succ_self _) hn)).symm

def prefixCell (C : Set (ℕ→ℕ)) (l : List ℕ) : Set C :=
  {w | PiNat.res w.val l.length=l}

theorem prefixCell_open (C : Set (ℕ→ℕ)) (l : List ℕ) : IsOpen (prefixCell C l) :=
  (isOpen_discrete ({l} : Set (List ℕ))).preimage
    ((continuous_prefix l.length).comp continuous_subtype_val)

def liveBase {X : Type*} [TopologicalSpace X] {C : Set (ℕ→ℕ)} (p : C→X) : Set X :=
  ⋂ l : List ℕ,coborder (p '' prefixCell C l)

theorem liveBase_residual {X : Type*} [TopologicalSpace X] {C : Set (ℕ→ℕ)} {p : C→X}
    (hopen : IsOpenMap p) : liveBase p ∈ residual X :=
  countable_iInter_mem.mpr (fun l=>coborder_mem_residual (hopen _ (prefixCell_open C l)).isLocallyClosed)

theorem liveBase_gdelta {X : Type*} [TopologicalSpace X] {C : Set (ℕ→ℕ)} {p : C→X}
    (hopen : IsOpenMap p) : IsGδ (liveBase p) :=
  IsGδ.iInter_of_isOpen (fun l=>(hopen _ (prefixCell_open C l)).isLocallyClosed.isOpen_coborder)

private theorem relative_cell_clopen {X : Type*} [TopologicalSpace X] {C : Set (ℕ→ℕ)} {p : C→X}
    (hopen : IsOpenMap p) (l : List ℕ) :
    IsClopen ((Subtype.val : liveBase p→X) ⁻¹' (p '' prefixCell C l)) := by
  let A := p '' prefixCell C l
  have oA : IsOpen A := hopen _ (prefixCell_open C l)
  have he : ((Subtype.val : liveBase p→X) ⁻¹' A) =
      (Subtype.val : liveBase p→X) ⁻¹' closure A := by
    ext x
    have hx : x.val∈coborder A := mem_iInter.mp x.2 l
    change x.val∈A ↔ x.val∈closure A
    refine ⟨fun h=>subset_closure h,fun h=>?_⟩
    have hBoth : x.val∈closure A ∩ coborder A := ⟨h,hx⟩
    rw [closure_inter_coborder] at hBoth
    exact hBoth
  exact ⟨he.symm ▸ isClosed_closure.preimage continuous_subtype_val,
    oA.preimage continuous_subtype_val⟩

def unpairLeft (n : ℕ) : ℕ := (Nat.pairEquiv.symm n).1
def unpairRight (n : ℕ) : ℕ := (Nat.pairEquiv.symm n).2

def profileTree {X : Type*} [TopologicalSpace X] {C : Set (ℕ→ℕ)} (p : C→X)
    (honto : Surjective p) (hopen : IsOpenMap p) : ClopenFiberTree (liveBase p) where
  has x l := x.val∈p '' prefixCell C (l.map unpairLeft)
  root x := by
    obtain ⟨w,hw⟩ := honto x.val
    exact ⟨w,rfl,hw⟩
  children x l hx := by
    obtain ⟨w,hw,hx⟩ := hx
    change PiNat.res w.val (l.map unpairLeft).length=l.map unpairLeft at hw
    let f (n : ℕ) := Nat.pairEquiv (w.val l.length,n)
    have hf : Injective f := fun _ _ e=>Prod.mk.inj (Nat.pairEquiv.injective e) |>.2
    apply (infinite_range_of_injective hf).mono
    rintro _ ⟨n,rfl⟩
    refine ⟨w,?_,hx⟩
    change PiNat.res w.val (((f n)::l).map unpairLeft).length=((f n)::l).map unpairLeft
    have he : unpairLeft (f n)=w.val l.length := by simp [unpairLeft,f]
    simp only [List.map_cons,List.length_cons,List.length_map,PiNat.res_succ,he]
    simpa only [List.length_map] using congrArg (w.val l.length :: ·) hw
  clopen l := relative_cell_clopen hopen (l.map unpairLeft)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set (ℕ→ℕ)} {p : C→X}
    (hC : IsClosed C) (hc : Continuous p) (ho : IsOpenMap p) (hs : Surjective p)

include hC hc in
theorem branch_left_data (b : (profileTree p hs ho).Body) :
    ∃ hw : unpairLeft ∘ b.1.2∈C, p ⟨unpairLeft ∘ b.1.2,hw⟩=b.1.1.val := by
  have h (n : ℕ) : ∃ z : C, PiNat.res z.val n=PiNat.res (unpairLeft ∘ b.1.2) n ∧
      p z=b.1.1.val := by
    obtain ⟨z,hz,hp⟩ := b.2 n
    exact ⟨z,by simpa [prefixCell,prefix_map] using hz,hp⟩
  choose v hv hV using h
  have he : Tendsto (fun n=>(v n).val) atTop (𝓝 (unpairLeft ∘ b.1.2)) :=
    tendsto_of_prefix hv
  have hw : unpairLeft ∘ b.1.2∈C := hC.mem_of_tendsto he (Eventually.of_forall fun n=>(v n).2)
  refine ⟨hw,?_⟩
  have ht : Tendsto v atTop (𝓝 (⟨unpairLeft ∘ b.1.2,hw⟩ : C)) :=
    IsInducing.subtypeVal.tendsto_nhds_iff.mpr he
  have hct : ContinuousAt p (⟨unpairLeft ∘ b.1.2,hw⟩ : C) := hc.continuousAt
  exact tendsto_nhds_unique (hct.tendsto.comp ht)
    (tendsto_const_nhds.congr (fun n=>(hV n).symm))

def writeFiber (b : (profileTree p hs ho).Body) :
    (p ⁻¹' liveBase p) × (ℕ→ℕ) :=
  let w : C := ⟨unpairLeft ∘ b.1.2,(branch_left_data hC hc ho hs b).choose⟩
  ⟨⟨w,by
      change p w∈liveBase p
      rw [(branch_left_data hC hc ho hs b).choose_spec]
      exact b.1.1.2⟩,unpairRight ∘ b.1.2⟩

def readFiber (q : (p ⁻¹' liveBase p) × (ℕ→ℕ)) :
    (profileTree p hs ho).Body := by
  let b (n : ℕ) := Nat.pairEquiv (q.1.val.val n,q.2 n)
  refine ⟨(⟨p q.1.val,q.1.2⟩,b),fun n=>?_⟩
  refine ⟨q.1.val,?_,rfl⟩
  have e : unpairLeft ∘ b=q.1.val.val := by
    funext i
    simp [unpairLeft,b]
  change PiNat.res q.1.val.val ((PiNat.res b n).map unpairLeft).length =
    (PiNat.res b n).map unpairLeft
  simp [prefix_map,e]

theorem read_writeFiber (b : (profileTree p hs ho).Body) :
    readFiber ho hs (writeFiber hC hc ho hs b)=b := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact (branch_left_data hC hc ho hs b).choose_spec
  · funext n
    change Nat.pairEquiv (unpairLeft (b.1.2 n),unpairRight (b.1.2 n))=b.1.2 n
    exact Nat.pairEquiv.apply_symm_apply _

theorem write_readFiber (q : (p ⁻¹' liveBase p) × (ℕ→ℕ)) :
    writeFiber hC hc ho hs (readFiber ho hs q)=q := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext n
    simp [writeFiber,readFiber,unpairLeft]
  · funext n
    simp [writeFiber,readFiber,unpairRight]

private theorem continuous_writeFiber : Continuous (writeFiber hC hc ho hs) := by
  have hproj : Continuous (fun b : (profileTree p hs ho).Body=>b.1.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi
    (fun n=>(continuous_of_discreteTopology (f:=unpairLeft)).comp ((continuous_apply n).comp hproj)))
    _ ) _).prodMk (continuous_pi (fun n=>(continuous_of_discreteTopology (f:=unpairRight)).comp
      ((continuous_apply n).comp hproj)))

omit [T2Space X] in
include hc in
private theorem continuous_readFiber : Continuous (readFiber ho hs) := by
  have hq : Continuous (fun q : (p ⁻¹' liveBase p) × (ℕ→ℕ)=>q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun q : (p ⁻¹' liveBase p) × (ℕ→ℕ)=>p q.1.val) := hc.comp hq
  apply Continuous.subtype_mk
  apply (Continuous.subtype_mk hx _).prodMk
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f:=Nat.pairEquiv)).comp
    (((continuous_apply n).comp (continuous_subtype_val.comp hq)).prodMk
      ((continuous_apply n).comp continuous_snd))

def fiberBodyHomeomorph : (profileTree p hs ho).Body ≃ₜ (p ⁻¹' liveBase p) × (ℕ→ℕ) where
  toFun := writeFiber hC hc ho hs
  invFun := readFiber ho hs
  left_inv := read_writeFiber hC hc ho hs
  right_inv := write_readFiber hC hc ho hs
  continuous_toFun := continuous_writeFiber hC hc ho hs
  continuous_invFun := continuous_readFiber hc ho hs

/-- Full open coded case: after shrinking the base by a residual
G-delta set, the homeomorphism preserves the original projection. -/
def codedOpenAbsorption :
    liveBase p × (ℕ→ℕ) ≃ₜ (p ⁻¹' liveBase p) × (ℕ→ℕ) :=
  (profileTree p hs ho).homeomorphBody.trans (fiberBodyHomeomorph hC hc ho hs)

theorem codedOpenAbsorption_projection (v : liveBase p × (ℕ→ℕ)) :
    p ((codedOpenAbsorption hC hc ho hs v).1.val)=v.1.val :=
  (branch_left_data hC hc ho hs ((profileTree p hs ho).homeomorphBody v)).choose_spec

#print axioms codedOpenAbsorption
#print axioms codedOpenAbsorption_projection
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace PiNat
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 920000

private theorem exists_countable_small_clopen_cover (W : Type*) [MetricSpace W]
    [SecondCountableTopology W] [ZeroDimensionalSpace W] [Nonempty W] {ε : ℝ} (hε : 0<ε) :
    ∃ V : ℕ→Set W,(∀ i,IsClopen (V i)) ∧ (∀ w,∃ i,w∈V i) ∧
      ∀ i x y,x∈V i → y∈V i → dist x y<ε := by
  choose O hO hxO hd using fun w : W =>
    exists_isClopen_mem_of_isOpen Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hε) : w∈Metric.ball w (ε/2))
  have hU : (univ : Set W) ⊆ ⋃ i : W,O i := fun w _=>mem_iUnion.mpr ⟨w,hxO w⟩
  obtain ⟨q,hq⟩ := (isLindelof_univ (X:=W)).indexed_countable_subcover
    O (fun x=>(hO x).isOpen) hU
  refine ⟨O ∘ q,fun i=>hO (q i),fun w=>mem_iUnion.mp (hq (mem_univ w)),?_⟩
  intro i x y hx hy
  have h1 : dist x (q i) < ε/2 := hd (q i) hx
  have h2 : dist y (q i) < ε/2 := hd (q i) hy
  have ht := dist_triangle x (q i) y
  rw [dist_comm (q i) y] at ht
  linarith

private def firstCell {W : Type*} (V : ℕ→Set W) (hV : ∀ w,∃ i,w∈V i) (w : W) : ℕ :=
  Nat.find (hV w)

private theorem firstCell_mem {W : Type*} (V : ℕ→Set W) (hV : ∀ w,∃ i,w∈V i) (w : W) :
    w∈V (firstCell V hV w) := Nat.find_spec (hV w)

private theorem continuous_firstCell {W : Type*} [TopologicalSpace W] (V : ℕ→Set W)
    (hV : ∀ w,∃ i,w∈V i) (hC : ∀ i,IsClopen (V i)) :
    Continuous (firstCell V hV) := by
  apply continuous_discrete_rng.mpr
  intro j
  have e : (firstCell V hV) ⁻¹' {j} = V j ∩ ⋂ i : Fin j,(V i.val)ᶜ := by
    ext w
    change firstCell V hV w=j ↔ w∈V j ∧ w∈⋂ i : Fin j,(V i.val)ᶜ
    constructor
    · intro hj
      refine ⟨hj ▸ firstCell_mem V hV w,mem_iInter.mpr (fun i=>?_ )⟩
      exact Nat.find_min (hV w) (hj.symm ▸ i.2)
    · rintro ⟨hj,hw⟩
      refine le_antisymm (Nat.find_min' (hV w) hj) (le_of_not_gt (fun hi=>?_))
      exact mem_iInter.mp hw ⟨_,hi⟩ (firstCell_mem V hV w)
  rw [e]
  exact (hC j).isOpen.inter (isOpen_iInter_of_finite (fun i=>(hC i.val).isClosed.isOpen_compl))

private theorem scale_small {ε : ℝ} (hε : 0<ε) : ∃ n : ℕ, 1/((n:ℝ)+1)<ε := by
  exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists

/-- The closed Baire-space coding required for the absorption proof.
Each coordinate chooses the first member of a small clopen cover.
A sequence in the closure gives a Cauchy sequence of actual points,
not just a compatible sequence in the noncomplete ambient metric. -/
theorem exists_closed_baire_code (W : Type*) [TopologicalSpace W] [PolishSpace W]
    [ZeroDimensionalSpace W] [Nonempty W] :
    ∃ f : W→(ℕ→ℕ),IsClosedEmbedding f := by
  let := upgradeIsCompletelyMetrizable W
  choose A hA hCov hDist using fun n : ℕ =>
    exists_countable_small_clopen_cover W (ε:=1/((n:ℝ)+1)) (by positivity)
  let f (x : W) (n : ℕ) := firstCell (A n) (hCov n) x
  have hf : Continuous f :=
    continuous_pi (fun n=>continuous_firstCell (A n) (hCov n) (hA n))
  have small {x y : W} {n : ℕ} (h : f x n=f y n) : dist x y<1/((n:ℝ)+1) := by
    have hx : x∈A n (f x n) := firstCell_mem _ _ _
    have hy : y∈A n (f y n) := firstCell_mem _ _ _
    exact hDist n (f x n) x y hx (h.symm ▸ hy)
  have hInd : IsInducing f := isInducing_iff_nhds.mpr (fun x=>?_ )
  · refine ⟨f,⟨⟨hInd,?_⟩,?_⟩⟩
    · intro x y he
      by_contra hn
      obtain ⟨n,hn⟩ := scale_small (dist_pos.mpr hn)
      exact (small (congrFun he n)).not_ge hn.le
    · apply closure_subset_iff_isClosed.mp
      intro b hb
      have hFind (n : ℕ) : ∃ w : W,f w∈PiNat.cylinder b n := by
        obtain ⟨_,hv,⟨w,rfl⟩⟩ := mem_closure_iff.mp hb _ (PiNat.isOpen_cylinder _ b n)
          (fun _ _=>rfl)
        exact ⟨w,hv⟩
      choose v hv using hFind
      have hc : CauchySeq v := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨n,hn⟩ := scale_small hε
        refine ⟨n+1,fun i hi j hj=>(small ?_).trans hn⟩
        exact (hv i n (lt_of_lt_of_le (Nat.lt_succ_self n) hi)).trans
          (hv j n (lt_of_lt_of_le (Nat.lt_succ_self n) hj)).symm
      obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
      have hB : Tendsto (f ∘ v) atTop (𝓝 b) := by
        apply tendsto_pi_nhds.mpr
        intro i
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (i+1)] with j hj
        exact (hv j i (lt_of_lt_of_le (Nat.lt_succ_self i) hj)).symm
      exact ⟨w,tendsto_nhds_unique (hf.continuousAt.tendsto.comp hw) hB⟩
  · apply le_antisymm
    · exact Filter.map_le_iff_le_comap.mp hf.continuousAt
    · intro U hU
      obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨n,hn⟩ := scale_small hε
      let V : Set (ℕ→ℕ) := (fun b : ℕ→ℕ=>b n) ⁻¹' {f x n}
      have hV : V∈𝓝 (f x) := ((isOpen_discrete ({f x n} : Set ℕ)).preimage
        (continuous_apply n)).mem_nhds rfl
      apply mem_of_superset (preimage_mem_comap hV)
      intro y hy
      exact hεU ((small hy).trans hn)

#print axioms exists_closed_baire_code
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 920000

theorem gdelta_subtype_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {D : Set X} (hD : IsGδ D) : PolishSpace D := by
  obtain ⟨U,hU,rfl⟩ := hD.eq_iInter_nat
  let _ (n : ℕ) : PolishSpace (U n) := (hU n).polishSpace
  let K : Set (∀ n : ℕ,U n) := {z | ∀ n : ℕ,(z n).val=(z 0).val}
  have hK : IsClosed K := by
    change IsClosed {z : (∀ n : ℕ,U n) | ∀ n : ℕ,(z n).val=(z 0).val}
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun n=>isClosed_eq
      (continuous_subtype_val.comp (continuous_apply n))
      (continuous_subtype_val.comp (continuous_apply 0)))
  let E : (⋂ n,U n) ≃ₜ K :=
    { toFun := fun x=>⟨fun n=>⟨x.val,mem_iInter.mp x.2 n⟩,fun _=>rfl⟩
      invFun := fun z=>⟨(z.val 0).val,mem_iInter.mpr (fun n=>z.2 n ▸ (z.val n).2)⟩
      left_inv := fun x=>Subtype.ext rfl
      right_inv := fun z=>Subtype.ext (funext fun n=>Subtype.ext ((z.2 n).symm))
      continuous_toFun := (continuous_pi (fun _=>
        continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        ((continuous_apply 0).comp continuous_subtype_val)).subtype_mk _ }
  let _ : PolishSpace K := IsClosed.polishSpace hK
  exact E.isClosedEmbedding.polishSpace

theorem zeroDimensional_subtype {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]
    (D : Set X) : ZeroDimensionalSpace D := by
  have hb := (IsInducing.subtypeVal : IsInducing (Subtype.val : D→X)).isTopologicalBasis
    (isTopologicalBasis_isClopen (X:=X))
  apply ZeroDimensionalSpace.of_isTopologicalBasis ?_ hb
  rintro _ ⟨U,hU,rfl⟩
  exact (show IsClopen U from hU).preimage continuous_subtype_val

def clopenBasisDomain (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] : Set X :=
  ⋂ U : countableBasis X,coborder (U : Set X)

theorem clopenBasisDomain_residual (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    clopenBasisDomain X∈residual X :=
  countable_iInter_mem.mpr (fun U =>
    coborder_mem_residual (isOpen_of_mem_countableBasis U.2).isLocallyClosed)

theorem clopenBasisDomain_gdelta (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    IsGδ (clopenBasisDomain X) :=
  IsGδ.iInter_of_isOpen (fun U=>
    (isOpen_of_mem_countableBasis U.2).isLocallyClosed.isOpen_coborder)

theorem clopenBasisDomain_zeroDimensional (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : ZeroDimensionalSpace (clopenBasisDomain X) := by
  have hb := (IsInducing.subtypeVal : IsInducing (Subtype.val : clopenBasisDomain X→X)).isTopologicalBasis
    (isBasis_countableBasis X)
  apply ZeroDimensionalSpace.of_isTopologicalBasis ?_ hb
  rintro _ ⟨U,hU,rfl⟩
  have oU := isOpen_of_mem_countableBasis hU
  have he : ((Subtype.val : clopenBasisDomain X→X) ⁻¹' U)=Subtype.val ⁻¹' closure U := by
    ext x
    change x.val∈U ↔ x.val∈closure U
    refine ⟨fun h=>subset_closure h,fun h=>?_⟩
    have hx : x.val∈coborder U := mem_iInter.mp x.2 ⟨U,hU⟩
    have hBoth : x.val∈closure U ∩ coborder U := ⟨h,hx⟩
    rwa [closure_inter_coborder] at hBoth
  exact ⟨he.symm ▸ isClosed_closure.preimage continuous_subtype_val,
    oU.preimage continuous_subtype_val⟩

#print axioms gdelta_subtype_polish
#print axioms clopenBasisDomain_zeroDimensional
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

private theorem restriction_open_mono {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    (p : W→X) {A B : Set X} (h : A⊆B) (ho : IsOpenMap (restriction p B)) :
    IsOpenMap (restriction p A) := by
  intro U hU
  obtain ⟨O,oO,hO⟩ := isOpen_induced_iff.mp hU
  let i (x : A) : B := ⟨x.val,h x.2⟩
  let VB : Set (p ⁻¹' B) := Subtype.val ⁻¹' O
  have oVB : IsOpen VB := oO.preimage continuous_subtype_val
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have e : restriction p A '' U = i ⁻¹' (restriction p B '' VB) := by
    ext x
    constructor
    · rintro ⟨w,hw,he⟩
      refine ⟨⟨w.val,h w.2⟩,?_,Subtype.ext (congrArg (fun a : A=>a.val) he)⟩
      change w.val∈O
      change w∈(Subtype.val : (p ⁻¹' A)→W) ⁻¹' O
      rwa [hO]
    · rintro ⟨w,hw,he⟩
      have hEq : p w.val=x.val := congrArg Subtype.val he
      let ww : (p ⁻¹' A) := ⟨w.val,by change p w.val∈A; rw [hEq]; exact x.2⟩
      refine ⟨ww,?_,Subtype.ext hEq⟩
      rw [←hO]
      exact hw
  rw [e]
  exact (ho VB oVB).preimage hi

/-- In the category-preserving situation of the identity-extended
reflection projections, the actual map has an open, surjective
restriction between residual G-delta spaces. The source restriction
is still zero-dimensional in its original subspace topology. -/
theorem exists_open_zeroDimensional_restriction {W X : Type*}
    [TopologicalSpace W] [PolishSpace W] [TopologicalSpace X] [PolishSpace X]
    (p : W→X) (hp : Continuous p) (hcat : Tendsto p (residual W) (residual X))
    (s : X→W) (sc : Continuous s) (so : IsOpenMap s) (hs : LeftInverse p s) :
    ∃ (X₀ : Set X) (W₀ : Set W) (q : W₀→X₀),
      X₀∈residual X ∧ IsGδ X₀ ∧ W₀∈residual W ∧ IsGδ W₀ ∧
      ZeroDimensionalSpace W₀ ∧ Continuous q ∧ IsOpenMap q ∧ Surjective q ∧
      ∀ w,(q w).val=p w.val := by
  let B := clopenBasisDomain W
  have hBr : B∈residual W := clopenBasisDomain_residual W
  have hBg : IsGδ B := clopenBasisDomain_gdelta W
  let _ : PolishSpace B := gdelta_subtype_polish hBg
  let _ : ZeroDimensionalSpace B := clopenBasisDomain_zeroDimensional W
  let f (w : B) := p w.val
  have hf : Continuous f := hp.comp continuous_subtype_val
  obtain ⟨A,hAr,hAg,hO⟩ := exists_residual_open_restriction f hf
  let X₀ := A ∩ s ⁻¹' B
  have hXr : X₀∈residual X := inter_mem hAr (tendsto_residual_of_isOpenMap sc so hBr)
  have hXg : IsGδ X₀ := hAg.inter (hBg.preimage sc)
  let W₀ := B ∩ p ⁻¹' X₀
  have hWr : W₀∈residual W := inter_mem hBr (hcat hXr)
  have hWg : IsGδ W₀ := hBg.inter (hXg.preimage hp)
  let E : W₀ ≃ₜ (f ⁻¹' X₀) :=
    { toFun := fun w=>⟨⟨w.val,w.2.1⟩,w.2.2⟩
      invFun := fun w=>⟨w.val.val,w.val.2,w.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let q := restriction f X₀ ∘ E
  have hq : Continuous q :=
    ((hf.comp continuous_subtype_val).subtype_mk _).comp E.continuous
  have hqO : IsOpenMap q := (restriction_open_mono f inter_subset_left hO).comp E.isOpenMap
  have hqS : Surjective q := by
    intro x
    let w : W₀ := ⟨s x.val,x.2.2,by change p (s x.val)∈X₀; rw [hs]; exact x.2⟩
    exact ⟨w,Subtype.ext (hs x.val)⟩
  have hZero : ZeroDimensionalSpace W₀ := by
    let _ : ZeroDimensionalSpace (f ⁻¹' X₀) := zeroDimensional_subtype _
    have hb := E.isEmbedding.isInducing.isTopologicalBasis
      (isTopologicalBasis_isClopen (X:=(f ⁻¹' X₀)))
    apply ZeroDimensionalSpace.of_isTopologicalBasis ?_ hb
    rintro _ ⟨U,hU,rfl⟩
    exact (show IsClopen U from hU).preimage E.continuous
  exact ⟨X₀,W₀,q,hXr,hXg,hWr,hWg,hZero,hq,hqO,hqS,fun _=>rfl⟩

/-- Concrete projection-preserving Cohen absorption used in the
reflection arm of 4.4.3. Nothing changes the original X-coordinate.
The second shrink is written in the actual subspace X₀; both it and
its preimage are residual G-delta in the spaces after the first shrink.
An independent Baire coordinate is the sole product stabilization. -/
theorem exists_projection_preserving_absorption {W X : Type*}
    [TopologicalSpace W] [PolishSpace W] [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (p : W→X) (hp : Continuous p) (hcat : Tendsto p (residual W) (residual X))
    (s : X→W) (sc : Continuous s) (so : IsOpenMap s) (hs : LeftInverse p s) :
    ∃ (X₀ : Set X) (W₀ : Set W) (q : W₀→X₀) (D : Set X₀),
      X₀∈residual X ∧ IsGδ X₀ ∧ W₀∈residual W ∧ IsGδ W₀ ∧
      D∈residual X₀ ∧ IsGδ D ∧ q ⁻¹' D∈residual W₀ ∧ IsGδ (q ⁻¹' D) ∧
      (∀ w,(q w).val=p w.val) ∧
      ∃ e : D × (ℕ→ℕ) ≃ₜ (q ⁻¹' D) × (ℕ→ℕ), ∀ x,q (e x).1.val=x.1.val := by
  obtain ⟨X₀,W₀,q,hX,hXg,hW,hWg,hZero,hq,hqO,hqS,hread⟩ :=
    exists_open_zeroDimensional_restriction p hp hcat s sc so hs
  let _ : PolishSpace W₀ := gdelta_subtype_polish hWg
  let _ : ZeroDimensionalSpace W₀ := hZero
  have hNX : Nonempty X₀ := (dense_of_mem_residual hX).nonempty.to_subtype
  let _ : Nonempty W₀ := hqS.nonempty
  obtain ⟨f,hf⟩ := exists_closed_baire_code W₀
  let E := hf.isEmbedding.toHomeomorph
  let p' : range f→X₀ := q ∘ E.symm
  have hC : Continuous p' := hq.comp E.symm.continuous
  have hO : IsOpenMap p' := hqO.comp E.symm.isOpenMap
  have hS : Surjective p' := hqS.comp E.symm.surjective
  let D := liveBase p'
  have hD : D∈residual X₀ := liveBase_residual hO
  have hDg : IsGδ D := liveBase_gdelta hO
  let H : (q ⁻¹' D) ≃ₜ (p' ⁻¹' D) := E.subtype (fun w=>by
    change q w∈D ↔ q (E.symm (E w))∈D
    rw [Homeomorph.symm_apply_apply])
  let Q : D×(ℕ→ℕ) ≃ₜ (p' ⁻¹' D)×(ℕ→ℕ) :=
    codedOpenAbsorption hf.isClosed_range hC hO hS
  let J : D×(ℕ→ℕ) ≃ₜ (q ⁻¹' D)×(ℕ→ℕ) := Q.trans (H.symm.prodCongr (Homeomorph.refl _))
  refine ⟨X₀,W₀,q,D,hX,hXg,hW,hWg,hD,hDg,tendsto_residual_of_isOpenMap hq hqO hD,
    hDg.preimage hq,hread,J,?_⟩
  intro x
  have hpQ : p' (Q x).1.val=x.1.val :=
    codedOpenAbsorption_projection hf.isClosed_range hC hO hS x
  change q (H.symm (Q x).1).val=x.1.val
  exact hpQ

#print axioms exists_open_zeroDimensional_restriction
#print axioms exists_projection_preserving_absorption
end
end InvariantsUniversality.Chapter4.CategoryAbsorption
