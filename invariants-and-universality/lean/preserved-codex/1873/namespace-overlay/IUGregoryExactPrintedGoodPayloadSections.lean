import IUGregoryExactPrintedWordBank
import Mathlib.Logic.Encodable.Basic

universe u v w
namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Filter Topology TopologicalSpace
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
end InvariantsUniversality.Chapter4.Interval1873Gregory
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedGoodPayloadRequests.one_bottom_code

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Filter Topology
open scoped Classical
noncomputable section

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

end
end InvariantsUniversality.Chapter4.Interval1873Gregory

#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.PrintedGoodPayloadRequests.one_bottom_code_supports
