import IUPrintedFieldcutFinalExactStock
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.List.OfFn

open Set Function TopologicalSpace MeasurableSpace MeasureTheory Ordinal
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u

abbrev HostBaire := ℕ→ℕ

def hostBaireWord (x : HostBaire) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n=>x i.val)

theorem hostBaireWord_succ (x : HostBaire) (n : ℕ) :
    hostBaireWord x (n+1)=hostBaireWord x n++[x n] := by
  unfold hostBaireWord
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

def hostBairePrefix (s : List ℕ) : Set HostBaire :=
  {x | hostBaireWord x s.length=s}

theorem hostBairePrefix_of_word_mem {x y : HostBaire} {n : ℕ} :
    y ∈ hostBairePrefix (hostBaireWord x n) ↔ ∀ i : Fin n,y i=x i := by
  change hostBaireWord y (hostBaireWord x n).length=hostBaireWord x n ↔ _
  have he : (hostBaireWord x n).length=n := List.length_ofFn
  rw [he,hostBaireWord,hostBaireWord,List.ofFn_inj,funext_iff]

theorem hostBairePrefix_basis {V : Set HostBaire} (ho : IsOpen V) {x : HostBaire} (hx : x∈V) :
    ∃ n,hostBairePrefix (hostBaireWord x n)⊆V := by
  obtain ⟨I,s,ch,hsub⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨I.sup id+1,fun y hy=>hsub ?_⟩
  intro i hi
  have le : i≤I.sup id := Finset.le_sup (f:=id) hi
  rw [hostBairePrefix_of_word_mem.1 hy ⟨i,Nat.lt_succ_of_le le⟩]
  exact (ch i hi).2

section ClosedTree
variable {Y : Type u} [TopologicalSpace Y]

/-- At each finite honest prefix use the closure of its image, not a
hypothetical analytic rank oracle. Each node test is closed. -/
def hostCoanalyticNode (f : HostBaire→Y) (s : List ℕ) : Set Y :=
  closure (f '' hostBairePrefix s)

def hostCoanalyticChild (f : HostBaire→Y) (y : Y) (t s : List ℕ) : Prop :=
  ∃ j,t=s++[j] ∧ y∈hostCoanalyticNode f t

theorem hostCoanalyticTree_illFounded_iff [T2Space Y] {f : HostBaire→Y} (hf : Continuous f)
    (y : Y) : ¬Acc (hostCoanalyticChild f y) [] ↔ y∈range f := by
  constructor
  · intro h
    obtain ⟨p,p0,hs⟩ := not_acc_iff_exists_descending_chain.1 h
    choose w hp hNode using hs
    have word (n : ℕ) : p n=hostBaireWord w n := by
      induction n with
      | zero => exact p0
      | succ n ih => rw [hp n,ih,hostBaireWord_succ]
    refine ⟨w,?_⟩
    by_contra hn
    obtain ⟨U,V,hU,hV,wU,yV,hDis⟩ := t2_separation hn
    obtain ⟨n,hnU⟩ := hostBairePrefix_basis (hU.preimage hf) wU
    have hSub : hostBairePrefix (hostBaireWord w (n+1))⊆hostBairePrefix (hostBaireWord w n) :=
      fun _ h=>hostBairePrefix_of_word_mem.2 fun i=>hostBairePrefix_of_word_mem.1 h i.castSucc
    have hy := hNode n
    rw [word] at hy
    have hs : f '' hostBairePrefix (hostBaireWord w (n+1)) ⊆ Vᶜ := by
      intro z hz
      obtain ⟨x,hx,he⟩ := hz
      intro hVx
      rw [←he] at hVx
      exact (Set.disjoint_left.1 hDis) (hnU (hSub hx)) hVx
    have hbad : y∈Vᶜ := closure_minimal hs hV.isClosed_compl hy
    exact hbad yV
  · rintro ⟨w,rfl⟩
    apply not_acc_iff_exists_descending_chain.2
    refine ⟨hostBaireWord w,rfl,fun n=>⟨w n,hostBaireWord_succ _ _,?_⟩⟩
    exact subset_closure ⟨w,hostBairePrefix_of_word_mem.2 (fun _=>rfl),rfl⟩

/-- Iterated removal of a node after all its literal children have
been removed. The index is an actual ordinal; its countability
is used to verify the Borel rank cuts below. -/
def hostCoanalyticCut (f : HostBaire→Y) (y : Y) (a : Ordinal.{0}) (s : List ℕ) : Prop :=
  ∀ j : ℕ,y∈hostCoanalyticNode f (s++[j]) →
    ∃ b : Iio a,hostCoanalyticCut f y b.val (s++[j])
termination_by a
decreasing_by exact b.property

theorem hostCoanalyticCut_acc (f : HostBaire→Y) (y : Y) (a : Ordinal.{0}) (s : List ℕ)
    (h : hostCoanalyticCut f y a s) : Acc (hostCoanalyticChild f y) s := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    rw [hostCoanalyticCut] at h
    refine ⟨s,fun t ht=>?_⟩
    obtain ⟨j,rfl,hj⟩ := ht
    obtain ⟨b,hb⟩ := h j hj
    exact ih b.val b.property (s++[j]) hb

theorem hostCoanalytic_acc_countableCut (f : HostBaire→Y) (y : Y) {s : List ℕ}
    (h : Acc (hostCoanalyticChild f y) s) :
    ∃ a : Iio (ω₁ : Ordinal.{0}),hostCoanalyticCut f y a.val s := by
  induction h with
  | intro s hs ih =>
    let C := {j : ℕ // y∈hostCoanalyticNode f (s++[j])}
    have hs' (j : C) : ∃ a : Iio (ω₁ : Ordinal.{0}),hostCoanalyticCut f y a.val (s++[j.val]) :=
      ih _ ⟨j.val,rfl,j.property⟩
    choose q hq using hs'
    let A := ⨆ j : C,Order.succ (q j).val
    have hA : A < ω₁ := Ordinal.iSup_lt_omega_one fun j=>(Cardinal.isSuccLimit_omega 1).succ_lt (q j).property
    refine ⟨⟨A,hA⟩,?_⟩
    rw [hostCoanalyticCut]
    intro j hC
    let i : C := ⟨j,hC⟩
    have ha : (q i).val<A := (Order.lt_succ _).trans_le (Ordinal.le_iSup _ i)
    exact ⟨⟨(q i).val,ha⟩,hq i⟩

theorem hostCoanalyticCut_measurable [MeasurableSpace Y] [BorelSpace Y]
    (f : HostBaire→Y) (a : Ordinal.{0}) (ha : a < ω₁) (s : List ℕ) :
    MeasurableSet {y | hostCoanalyticCut f y a s} := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    let _ : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    have eq : {y | hostCoanalyticCut f y a s}=
        ⋂ j : ℕ,(hostCoanalyticNode f (s++[j]))ᶜ ∪ ⋃ b : Iio a,{y | hostCoanalyticCut f y b.val (s++[j])} := by
      ext y
      simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,mem_iUnion]
      rw [hostCoanalyticCut]
      exact forall_congr' fun _=> imp_iff_not_or
    rw [eq]
    exact MeasurableSet.iInter fun j=>isClosed_closure.measurableSet.compl.union
      (MeasurableSet.iUnion fun b=>ih b.val b.property (b.property.trans ha) (s++[j]))

end ClosedTree

/-- Every coanalytic set has an actual omega-one indexed Borel cover
by subsets of itself. This proof constructs the rank cuts from a
closed prefix tree for its analytic complement. -/
theorem hostCoanalytic_borel_exhaustion {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (S : Set Y) (hs : AnalyticSet Sᶜ) :
    ∃ B : Iio (ω₁ : Ordinal.{0})→Set Y,
      (∀ a,MeasurableSet (B a)) ∧ S=⋃ a,B a := by
  rw [AnalyticSet] at hs
  rcases hs with e|⟨f,hf,rf⟩
  · have hS : S=Set.univ := compl_empty_iff.mp e
    refine ⟨fun _=>Set.univ,fun _=>MeasurableSet.univ,?_⟩
    ext y
    rw [hS,mem_iUnion]
    exact ⟨fun _=>⟨⟨0,Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩,trivial⟩,fun _=>trivial⟩
  · refine ⟨fun a=>{y | hostCoanalyticCut f y a.val []},
      fun a=>hostCoanalyticCut_measurable f a.val a.property [],?_⟩
    ext y
    rw [mem_iUnion]
    change y∈S ↔ ∃ a : Iio (ω₁ : Ordinal.{0}),hostCoanalyticCut f y a.val []
    have he : y∈S ↔ Acc (hostCoanalyticChild f y) [] := by
      rw [← not_iff_not,hostCoanalyticTree_illFounded_iff hf y,rf]
      rfl
    exact he.trans ⟨hostCoanalytic_acc_countableCut f y,
      fun ⟨a,ha⟩=>hostCoanalyticCut_acc f y a.val [] ha⟩

#print axioms hostCoanalyticTree_illFounded_iff
#print axioms hostCoanalyticCut_measurable
#print axioms hostCoanalytic_borel_exhaustion

end
end InvariantsUniversality.MarkedTable
