import IUPrintedPairedReachableExecutionStock
import IUPrintedConcreteTerminalExtraClassStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000

namespace PrintedConcretePairReadback

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

/-- The raw donor avoids full original class keys. Turn the finite list of
forbidden source cell codes into actual representatives, and then replace
the donor by the canonical raw representative of its new physical class.
Every lower port remains unchanged because it belongs to that class and
to a genuinely two-sided lower singleton. No reachability hypothesis is
used for this donor interface. -/
theorem literalFreshExtraTrial
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q
      (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a) (q r : Rank a) (hq : q.1=k.1+1)
    (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent)
    {W : Bool→List (PrintedRawFiniteRead L S)} {V : Finset (PrintedRawPairSource (a:=a))}
    (G : PrintedActualChartFiniteState P S k
      (fun b=>(F b).map (if b then
        printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) y
        else printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) x))
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W V) (part : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(G.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).domain)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b V (G.pick b)
        (printedRawExtraClassSlot S P k r hr b hb w i)) z := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
  let z := fun b=>(F b).map (if b then C y else C x)
  let p := (scheduleNode S r).physicalParentCode w
  let raw := printedRawExtraClassSlot S P k r hr b hb w
  let domain := (G.packet.extraClasses b p).domain
  let Ports := printedExtraClassFiniteLowerPorts S P k q hq b V
  let index (d : Ports) := G.pick b q d.val.index
  let M := G.packet.installedMotion P S gap k
  have hd (d : Ports) :
      d.val∈V ∧ d.val=(⟨b,q,d.val.index⟩ : PrintedRawPairSource (a:=a)) ∧
      (P.classDigitRaw S k q hq b d.val.index).1.1=.twoSided := by
    obtain ⟨hV,hS,hQ,hK⟩ := Finset.mem_filter.mp d.2
    refine ⟨hV,?_,hK⟩
    rcases he : d.val with ⟨s,t,j⟩
    rw [he] at hS hQ
    change s=b at hS
    change t=q at hQ
    simp only [hS,hQ]
  have hPlaced (d : Ports) :
      (M.side b).perm q (index d)=d.val.index :=
    G.placed b q d.val.index ((hd d).2.1 ▸ (hd d).1) G.packet (fun _=>Finset.Subset.refl _)
  have hIndex : Injective index := by
    intro d e hEq
    have hij : d.val.index=e.val.index := (hPlaced d).symm.trans
      ((congrArg ((M.side b).perm q) hEq).trans (hPlaced e))
    apply Subtype.ext
    exact (hd d).2.1.trans ((congrArg (fun i=>(⟨b,q,i⟩ : PrintedRawPairSource (a:=a))) hij).trans
      (hd e).2.1.symm)
  have hTwo (d : Ports) : (P.classDigitRaw S k q hq b (index d)).1.1=.twoSided := by
    apply (M.twoSided q hq b (index d)).1
    rw [hPlaced d]
    exact (hd d).2.2
  have hKey (i : ℕ) : P.extraClassKey S k r hr b hb (raw i)=(p,i) :=
    printedRawExtraClassSlot_class S P k r hr b hb w i
  change PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
    (fun i : ℕ=>i∉domain)
    (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b V (G.pick b) (raw i)) z
  intro score _ N
  let _ : Fintype Ports := by
    dsimp only [Ports,printedExtraClassFiniteLowerPorts]
    infer_instance
  let names : Finset Ports := Finset.univ
  let lower : List (ℕ×Bool) := names.toList.map (fun d=>(index d,score d))
  have hLower : (lower.map Prod.fst).Nodup := by
    simpa only [lower,List.map_map,Function.comp_def] using (Finset.nodup_toList names).map hIndex
  let forbidden := domain∪N
  let Used := forbidden.image raw
  obtain ⟨j,hW,hNew,hBits⟩ := R.terminal_newExtraClass parts A hA q r hq hr h b hb w
    lower hLower Used part
  let i := (P.extraClassKey S k r hr b hb j).2
  have hj : P.extraClassKey S k r hr b hb j=(p,i) :=
    Prod.ext (congrArg (scheduleNode S r).physicalParentCode hW) rfl
  have hi : i∉forbidden := by
    intro hi
    exact hNew (raw i) (Finset.mem_image_of_mem raw hi) (hj.trans (hKey i).symm)
  refine ⟨i,fun hD=>hi (Finset.mem_union_left _ hD),fun hN=>hi (Finset.mem_union_right _ hN),?_⟩
  intro d
  change occurrenceReadRaw P S k z (.bit b q r h (raw i) (index d))=score d
  have hL : (index d,score d)∈lower := List.mem_map.mpr
    ⟨d,Finset.mem_toList.mpr (by simp only [names,Finset.mem_univ]),rfl⟩
  exact (P.extraCommon_read_alias S k q r h hq hr b hb z R.compatible
    (raw i) j (index d) ((hKey i).trans hj.symm) (hTwo d)).trans (hBits _ hL)

/-- Anonymous consumers check the exact chronological extra-role field
shape, with the canonical source parent used by the dispatcher. -/
example
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q
      (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a) {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S P k
      (fun b=>(F b).map (if b then
        printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) y
        else printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) x)) B U)
    (part : ℕ) :
    ∀ (n : Fin T.order.length) (G : T.Stage n.1)
      (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
      (b : Bool) (hb : P.extra b=true) (key : PrintedExtraClassKey),
      T.order.get n=.extra r b key →
      ∀ (J : ℕ), (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R → P.extraClassKey S k r hr b hb J=key →
      PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
        (fun i : ℕ=>i∉(G.packet.extraClasses b ((scheduleNode S r).physicalParentCode
          (T.sourceParent G b r J))).domain)
        (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b (T.active n.1) (G.pick b)
          (printedRawExtraClassSlot S P k r hr b hb (T.sourceParent G b r J) i))
        (fun d=>(F d).map (if d then
          printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) y
          else printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) x)) := by
  intro n G q r hq hr h b hb _ _ J _ _
  exact R.literalFreshExtraTrial parts A hA gap q r hq hr h b hb (T.sourceParent G b r J) G part


end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.literalFreshExtraTrial
