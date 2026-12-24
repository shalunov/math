import IUPrintedPairedChronologicalExecutorStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.PhysicalPairCompatible.bit_eq_of_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k q r : Rank a}
    (h : q.1+1=r.1) {z : Bool→Diagram (printedDiagramSpec S)} (hz : P.PhysicalPairCompatible S k z)
    (b c : Bool) (i j l m : ℕ)
    (he : P.bitOwner S k q r (printedPairEdgeMode k q r h) b i j =
      P.bitOwner S k q r (printedPairEdgeMode k q r h) c l m) :
    occurrenceReadRaw P S k z (.bit b q r h i j)=occurrenceReadRaw P S k z (.bit c q r h l m) := by
  let X := PrintedPairOccurrence.bit b q r h i j
  let Y := PrintedPairOccurrence.bit c q r h l m
  have e : P.occurrenceOwner S k X=P.occurrenceOwner S k Y := congrArg (PrintedPairOwner.bit r) he
  have hh : congrArg PrintedPairOwner.Fibre e = (rfl : Bool=Bool) := Subsingleton.elim _ _
  have hCast : Eq.mp (congrArg PrintedPairOwner.Fibre e) (occurrenceReadRaw P S k z X) =
      occurrenceReadRaw P S k z X :=
    congrArg (fun h : Bool=Bool=>Eq.mp h (occurrenceReadRaw P S k z X)) hh
  exact hCast.symm.trans (hz X Y e)

/-- One exact common-bit score is enough for both raw incarnations.
This uses the owner equality in the ACTUAL receiving chart, not
equality between independent raw coupling coordinates. -/
theorem TypedPairFinitePackets.transferCommonScore {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (G : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (h : q.1+1=r.1)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (x z : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k (fun b=>(F b).map (x b)))
    (hz : P.PhysicalPairCompatible S k z)
    (i j u v : Bool→ℕ)
    (hU : ∀ b,G.stableVertex P S k r b ((F b).perm r (i b)) (u b))
    (hL : ∀ b,G.stableVertex P S k q b ((F b).perm q (j b)) (v b))
    (he : P.bitOwner S k q r (printedPairEdgeMode k q r h) false (u false) (v false) =
      P.bitOwner S k q r (printedPairEdgeMode k q r h) true (u true) (v true))
    (hLeft : occurrenceReadRaw P S k x (.bit false q r h (i false) (j false))=
      occurrenceReadRaw P S k z (.bit false q r h (u false) (v false))) :
    occurrenceReadRaw P S k x (.bit true q r h (i true) (j true))=
      occurrenceReadRaw P S k z (.bit true q r h (u true) (v true)) := by
  let y := fun b=>(F b).map (x b)
  let w := fun b=>(G.installedReindex P S k b).map (y b)
  have hy : P.PhysicalPairCompatible S k w := (G.installedMotion P S gap k).keeps_chart y hx
  have read (b : Bool) :
      occurrenceReadRaw P S k w (.bit b q r h (u b) (v b))=
        occurrenceReadRaw P S k x (.bit b q r h (i b) (j b)) :=
    (G.stableVertices_bitTarget G (fun _=>Finset.Subset.refl _) P S k q r h y b
      ((F b).perm r (i b)) (u b) ((F b).perm q (j b)) (v b) (hU b) (hL b)).trans
      (P.readBit_movetoImage S k q r h F x b (i b) (j b))
  exact (read true).symm.trans
    ((hy.bit_eq_of_owner h false true _ _ _ _ he).symm.trans
      ((read false).trans (hLeft.trans (hz.bit_eq_of_owner h false true _ _ _ _ he))))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.transferCommonScore


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.firstClassCommon_same_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : k.1+1=r.1)
    (b c : Bool) (u v i j : ℕ)
    (hClass : P.firstClassKey S k r hr.symm b u=P.firstClassKey S k r hr.symm c v)
    (hCommon₀ : P.splitCommonRaw S k b i) (hCommon₁ : P.splitCommonRaw S k c j)
    (hOwner : P.vertexOwner S k k b i=P.vertexOwner S k k c j) :
    P.bitOwner S k k r (printedPairEdgeMode k k r hr) b u i =
      P.bitOwner S k k r (printedPairEdgeMode k k r hr) c v j := by
  unfold printedPairEdgeMode
  rw [dite_eq_left hr.symm]
  change (if P.splitCommonRaw S k b i then
    PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm b u) (P.vertexOwner S k k b i)
    else PrintedPairBitOwner.ordinary _ _) =
    (if P.splitCommonRaw S k c j then
      PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm c v) (P.vertexOwner S k k c j)
    else PrintedPairBitOwner.ordinary _ _)
  rw [ite_eq_left hCommon₀,ite_eq_left hCommon₁,hClass,hOwner]

theorem PairWindowSpec.extraClassCommon_same_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (b : Bool) (hb : P.extra b=true) (u v i j : ℕ)
    (hClass : P.extraClassKey S k r hr b hb u=P.extraClassKey S k r hr b hb v)
    (hCommon₀ : (P.classDigitRaw S k q hq b i).1.1=.twoSided)
    (hCommon₁ : (P.classDigitRaw S k q hq b j).1.1=.twoSided)
    (hOwner : P.vertexOwner S k q b i=P.vertexOwner S k q b j) :
    P.bitOwner S k q r (printedPairEdgeMode k q r h) b u i =
      P.bitOwner S k q r (printedPairEdgeMode k q r h) b v j := by
  have hn : r.1≠k.1+1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one (k.1+1)).ne.symm
  unfold printedPairEdgeMode
  rw [dite_eq_right hn,dite_eq_left hr]
  change
    (if H : P.extra b=true ∧ (P.classDigitRaw S k q hq b i).1.1=.twoSided then
       PrintedPairBitOwner.extraCommon b (P.extraClassKey S k r hr b H.1 u) (P.vertexOwner S k q b i)
     else PrintedPairBitOwner.ordinary _ _) =
    (if H : P.extra b=true ∧ (P.classDigitRaw S k q hq b j).1.1=.twoSided then
       PrintedPairBitOwner.extraCommon b (P.extraClassKey S k r hr b H.1 v) (P.vertexOwner S k q b j)
     else PrintedPairBitOwner.ordinary _ _)
  rw [dite_eq_left ⟨hb,hCommon₀⟩,dite_eq_left ⟨hb,hCommon₁⟩,hClass,hOwner]

/-- A common first-class bit is certified at class placement, not
tested again as an independent bit when a member of that class enters.
The two slots need not belong to the same side. -/
theorem PairWindowSpec.inherit_firstClass_common_score {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : k.1+1=r.1)
    (x y : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k x) (hy : P.PhysicalPairCompatible S k y)
    (b c : Bool) (u v i j U V I J : ℕ)
    (hC : P.firstClassKey S k r hr.symm b u=P.firstClassKey S k r hr.symm c v)
    (hC' : P.firstClassKey S k r hr.symm b U=P.firstClassKey S k r hr.symm c V)
    (hc₀ : P.splitCommonRaw S k b i) (hc₁ : P.splitCommonRaw S k c j)
    (hc₂ : P.splitCommonRaw S k b I) (hc₃ : P.splitCommonRaw S k c J)
    (hO : P.vertexOwner S k k b i=P.vertexOwner S k k c j)
    (hO' : P.vertexOwner S k k b I=P.vertexOwner S k k c J)
    (hRead : occurrenceReadRaw P S k x (.bit b k r hr u i)=
      occurrenceReadRaw P S k y (.bit b k r hr U I)) :
    occurrenceReadRaw P S k x (.bit c k r hr v j)=
      occurrenceReadRaw P S k y (.bit c k r hr V J) := by
  have a := P.firstClassCommon_same_owner S k r hr b c u v i j hC hc₀ hc₁ hO
  have b' := P.firstClassCommon_same_owner S k r hr b c U V I J hC' hc₂ hc₃ hO'
  exact (hx.bit_eq_of_owner hr b c u i v j a).symm.trans
    (hRead.trans (hy.bit_eq_of_owner hr b c U I V J b'))

/-- In the extra-class action the same finite score is inherited on
the two-sided singleton vertices of the preceding class roster. -/
theorem PairWindowSpec.inherit_extraClass_common_score {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (x y : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k x) (hy : P.PhysicalPairCompatible S k y)
    (b : Bool) (hb : P.extra b=true) (u v i j U V I J : ℕ)
    (hC : P.extraClassKey S k r hr b hb u=P.extraClassKey S k r hr b hb v)
    (hC' : P.extraClassKey S k r hr b hb U=P.extraClassKey S k r hr b hb V)
    (hc₀ : (P.classDigitRaw S k q hq b i).1.1=.twoSided)
    (hc₁ : (P.classDigitRaw S k q hq b j).1.1=.twoSided)
    (hc₂ : (P.classDigitRaw S k q hq b I).1.1=.twoSided)
    (hc₃ : (P.classDigitRaw S k q hq b J).1.1=.twoSided)
    (hO : P.vertexOwner S k q b i=P.vertexOwner S k q b j)
    (hO' : P.vertexOwner S k q b I=P.vertexOwner S k q b J)
    (hRead : occurrenceReadRaw P S k x (.bit b q r h u i)=
      occurrenceReadRaw P S k y (.bit b q r h U I)) :
    occurrenceReadRaw P S k x (.bit b q r h v j)=
      occurrenceReadRaw P S k y (.bit b q r h V J) := by
  have a := P.extraClassCommon_same_owner S k q r h hq hr b hb u v i j hC hc₀ hc₁ hO
  have b' := P.extraClassCommon_same_owner S k q r h hq hr b hb U V I J hC' hc₂ hc₃ hO'
  exact (hx.bit_eq_of_owner h b b u i v j a).symm.trans
    (hRead.trans (hy.bit_eq_of_owner h b b U I V J b'))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.inherit_firstClass_common_score
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.inherit_extraClass_common_score


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- An actual raw bit edge in a printed pair. Source and target
edges may have different representative members and side tags. -/
structure PrintedChartBitPort (a : Ordinal.{u}) where
  side : Bool
  lower : Rank a
  upper : Rank a
  succession : lower.1+1=upper.1
  row : ℕ
  col : ℕ

def PrintedChartBitPort.occurrence {a : Ordinal.{u}} (d : PrintedChartBitPort a) :
    PrintedPairOccurrence a :=
  .bit d.side d.lower d.upper d.succession d.row d.col

def PrintedChartBitPort.owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (d : PrintedChartBitPort a) :
    PrintedPairOwner a :=
  P.occurrenceOwner S k d.occurrence

def PrintedChartBitPort.value {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (d : PrintedChartBitPort a) : Bool :=
  occurrenceReadRaw P S k z (.bit d.side d.lower d.upper d.succession d.row d.col)

def PrintedChartBitPort.move {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (d : PrintedChartBitPort a) : PrintedChartBitPort a :=
  { d with row := (M.side d.side).perm d.upper d.row, col := (M.side d.side).perm d.lower d.col }

theorem PrintedChartBitPort.owner_move_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (d e : PrintedChartBitPort a) :
    (d.move M).owner S P k=(e.move M).owner S P k ↔ d.owner S P k=e.owner S P k :=
  M.owner d.occurrence e.occurrence

theorem PrintedChartBitPort.value_eq_of_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (d e : PrintedChartBitPort a) (h : d.owner S P k=e.owner S P k) :
    d.value S P k z=e.value S P k z := by
  rcases d with ⟨b,q,r,h₀,i,j⟩
  rcases e with ⟨c,q',r',h₁,u,v⟩
  change PrintedPairOwner.bit r _=PrintedPairOwner.bit r' _ at h
  simp only [PrintedPairOwner.bit.injEq] at h
  obtain ⟨eq,he⟩ := h
  subst r'
  have eq : q=q' := occurrencePredUnique h₀ h₁
  subst q'
  exact hz.bit_eq_of_owner h₀ b c i j u v he

/-- The finite score compiler. Every target port is identified by
the owner of its image under a DATA-FREE legal temporary motion.
One prospective action can thus prescribe bits to old endpoints
on both sides, including virtual class endpoints. The proof does
not assume the trial already agrees with any source bit. -/
theorem PrintedChartBitPort.consistent_center_scores {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {J : Type} {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (source target : J→PrintedChartBitPort a)
    (placed : ∀ j,((source j).move M).owner S P k=(target j).owner S P k) :
    ∀ i j,(source i).owner S P k=(source j).owner S P k →
      (target i).value S P k z=(target j).value S P k z := by
  intro i j hs
  have ht := (placed i).symm.trans (((source i).owner_move_iff M (source j)).mpr hs)
  exact (target i).value_eq_of_owner S P k z hz (target j) (ht.trans (placed j))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartBitPort.consistent_center_scores


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A first-class trial may leave its representative unplaced
on an infinite side. Its lower common incidence still reads
exactly the proposed target owner, once its class coordinate
and the physical lower vertex are matched. -/
theorem PrintedChartBitPort.firstClassTrial_lower_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k r : Rank a} (hr : k.1+1=r.1)
    (M : P.PhysicalPairMotion S k) (b : Bool) (i j I J : ℕ)
    (hC : P.firstClassKey S k r hr.symm b ((M.side b).perm r i)=P.firstClassKey S k r hr.symm b I)
    (hV : (M.side b).perm k j=J) (hCommon : P.splitCommonRaw S k b J) :
    ((⟨b,k,r,hr,i,j⟩ : PrintedChartBitPort a).move M).owner S P k=
      (⟨b,k,r,hr,I,J⟩ : PrintedChartBitPort a).owner S P k := by
  have hCommon' : P.splitCommonRaw S k b ((M.side b).perm k j) := hV.symm ▸ hCommon
  have hV' : P.vertexOwner S k k b ((M.side b).perm k j)=P.vertexOwner S k k b J :=
    congrArg (P.vertexOwner S k k b) hV
  exact congrArg (PrintedPairOwner.bit r)
    (P.firstClassCommon_same_owner S k r hr b b ((M.side b).perm r i) I ((M.side b).perm k j) J
      hC hCommon' hCommon hV')

/-- Only the two-sided singleton columns participate in the
extra-class scope. Like the first-class placement this is a
class-coordinate check, not a chosen representative equality. -/
theorem PrintedChartBitPort.extraClassTrial_lower_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k q r : Rank a}
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (M : P.PhysicalPairMotion S k) (b : Bool) (hb : P.extra b=true) (i j I J : ℕ)
    (hC : P.extraClassKey S k r hr b hb ((M.side b).perm r i)=P.extraClassKey S k r hr b hb I)
    (hV : (M.side b).perm q j=J) (hCommon : (P.classDigitRaw S k q hq b J).1.1=.twoSided) :
    ((⟨b,q,r,h,i,j⟩ : PrintedChartBitPort a).move M).owner S P k=
      (⟨b,q,r,h,I,J⟩ : PrintedChartBitPort a).owner S P k := by
  have hCommon' : (P.classDigitRaw S k q hq b ((M.side b).perm q j)).1.1=.twoSided := hV.symm ▸ hCommon
  have hV' : P.vertexOwner S k q b ((M.side b).perm q j)=P.vertexOwner S k q b J :=
    congrArg (P.vertexOwner S k q b) hV
  exact congrArg (PrintedPairOwner.bit r)
    (P.extraClassCommon_same_owner S k q r h hq hr b hb ((M.side b).perm r i) I ((M.side b).perm q j) J
      hC hCommon' hCommon hV')

/-- For actual incidences, including upper bits at a forced
singleton, both raw occurrences are truly matched. -/
theorem PrintedChartBitPort.physicalTrial_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k q r : Rank a} (h : q.1+1=r.1)
    (M : P.PhysicalPairMotion S k) (b : Bool) (i j I J : ℕ)
    (hI : (M.side b).perm r i=I) (hJ : (M.side b).perm q j=J) :
    ((⟨b,q,r,h,i,j⟩ : PrintedChartBitPort a).move M).owner S P k=
      (⟨b,q,r,h,I,J⟩ : PrintedChartBitPort a).owner S P k := by
  have he : ((⟨b,q,r,h,i,j⟩ : PrintedChartBitPort a).move M)=⟨b,q,r,h,I,J⟩ := by
    unfold PrintedChartBitPort.move
    rw [hI,hJ]
  rw [he]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartBitPort.firstClassTrial_lower_owner
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartBitPort.extraClassTrial_lower_owner


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A score request for a single actual physical role. The trial
coordinate may vary over any base carrier; the finite ports
belong to one prospective action and its already placed endpoints.
Only built-in equalities between source owners restrict the scores. -/
def PrintedRoleTrialBase {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {I : Type v} {J : Type w} (admissible : I→Prop) (port : I→J→PrintedChartBitPort a)
    (x : Bool→Diagram (printedDiagramSpec S)) : Prop :=
  ∀ w : J→Bool,
    (∀ i,admissible i→∀ l m,(port i l).owner S P k=(port i m).owner S P k→w l=w m) →
    ∀ N : Finset I, ∃ i,admissible i ∧ i∉N ∧ ∀ j,(port i j).value S P k x=w j

/-- The finite-placement oracle is invoked only with arbitrary
owner-consistent bit prescriptions; target charts play no role
in its hypothesis. Data-free completions make the constraints
consistent for every admissible trial simultaneously. -/
theorem printedActualRoleTrial_of_owner_motions
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {I : Type v} {J : Type w}
    (admissible : I→Prop) (port : I→J→PrintedChartBitPort a)
    (x : Bool→Diagram (printedDiagramSpec S))
    (h : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) admissible port x)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (target : J→PrintedChartBitPort a)
    (dataFree : ∀ i,admissible i→∃ M : P.PhysicalPairMotion S k,
      ∀ j,((port i j).move M).owner S P k=(target j).owner S P k) :
    ∀ N : Finset I, ∃ i,admissible i ∧ i∉N ∧
      ∀ j,(port i j).value S P k x=(target j).value S P k z := by
  apply h (fun j=>(target j).value S P k z)
  intro i hi
  obtain ⟨M,hM⟩ := dataFree i hi
  intro l m he
  have shared := ((port i l).owner_move_iff M (port i m)).mpr he
  exact (target l).value_eq_of_owner S P k z hz (target m) ((hM l).symm.trans (shared.trans (hM m)))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualRoleTrial_of_owner_motions

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

def oldIndices (A : Finset (PrintedRawPairSource (a:=a))) (b : Bool) (r : Rank a) : Finset ℕ :=
  (A.filter (fun e=>e.side=b ∧ e.rank=r)).image PrintedRawPairSource.index

theorem mem_oldIndices (b : Bool) (r : Rank a) (j : ℕ) :
    j∈oldIndices A b r ↔ (⟨b,r,j⟩ : PrintedRawPairSource)∈A := by
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := Finset.mem_image.mp h
    obtain ⟨hA,hS,hR⟩ := Finset.mem_filter.mp he
    rcases e with ⟨z,q,i⟩
    change z=b at hS
    change q=r at hR
    change i=j at hj
    simpa only [hS,hR,hj] using hA
  · intro h
    exact Finset.mem_image.mpr ⟨⟨b,r,j⟩,Finset.mem_filter.mpr ⟨h,rfl,rfl⟩,rfl⟩

theorem pick_injOn_oldIndices (B : PrintedActualChartFiniteState P S k x F W A)
    (b : Bool) (r : Rank a) : Set.InjOn (B.pick b r) (oldIndices A b r) := by
  intro j hj m hm he
  have h₁ := B.placed b r j ((mem_oldIndices b r j).mp hj) B.packet (fun _=>Finset.Subset.refl _)
  have h₂ := B.placed b r m ((mem_oldIndices b r m).mp hm) B.packet (fun _=>Finset.Subset.refl _)
  rw [he] at h₁
  exact h₁.symm.trans h₂

def lowerPorts (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (q r : Rank a) (h : q.1+1=r.1) (J : ℕ) :
    List (ℕ×Bool) :=
  (oldIndices A b q).toList.map (fun m=> (B.pick b q m,occurrenceReadRaw P S k z (.bit b q r h J m)))

def upperPorts (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r t : Rank a) (h : r.1+1=t.1) (J : ℕ) :
    List (ℕ×Bool) :=
  (oldIndices A b t).toList.map (fun j=> (B.pick b t j,occurrenceReadRaw P S k z (.bit b r t h j J)))

theorem lowerPorts_nodup (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (q r : Rank a) (h : q.1+1=r.1) (J : ℕ) :
    ((B.lowerPorts z b q r h J).map Prod.fst).Nodup := by
  simp only [lowerPorts,List.map_map,Function.comp_def]
  apply (Finset.nodup_toList _).map_on
  intro i hi j hj he
  exact B.pick_injOn_oldIndices b q (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) he

theorem upperPorts_nodup (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r t : Rank a) (h : r.1+1=t.1) (J : ℕ) :
    ((B.upperPorts z b r t h J).map Prod.fst).Nodup := by
  simp only [upperPorts,List.map_map,Function.comp_def]
  apply (Finset.nodup_toList _).map_on
  intro i hi j hj he
  exact B.pick_injOn_oldIndices b t (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) he

theorem lowerPorts_mem (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (q r : Rank a) (h : q.1+1=r.1) (J m : ℕ)
    (hm : (⟨b,q,m⟩ : PrintedRawPairSource)∈A) :
    (B.pick b q m,occurrenceReadRaw P S k z (.bit b q r h J m))∈B.lowerPorts z b q r h J :=
  List.mem_map_of_mem (Finset.mem_toList.mpr ((mem_oldIndices b q m).mpr hm))

theorem upperPorts_mem (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r t : Rank a) (h : r.1+1=t.1) (J j : ℕ)
    (hj : (⟨b,t,j⟩ : PrintedRawPairSource)∈A) :
    (B.pick b t j,occurrenceReadRaw P S k z (.bit b r t h j J))∈B.upperPorts z b r t h J :=
  List.mem_map_of_mem (Finset.mem_toList.mpr ((mem_oldIndices b t j).mpr hj))

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.lowerPorts_nodup
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.upperPorts_mem

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem old_or_fresh {b : Bool} {r : Rank a} {J : ℕ}
    (e : PrintedRawPairSource (a:=a)) (he : e∈A∪{⟨b,r,J⟩}) :
    e∈A ∨ e=⟨b,r,J⟩ := (Finset.mem_union.mp he).imp_right Finset.mem_singleton.mp

/-- Exact ordinary successor stage. Already installed path heads have
all of their requested rungs frozen before this part of the processing.
The only newly complete tests are actual incoming or outgoing bit ports. -/
def addOrdinarySuccessorPorts (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S))
    (hZ : ∀ b R,R∈W b→R.targetHolds (z b))
    (b : Bool) (q r : Rank a) (hr : q.1+1=r.1)
    (J i : ℕ) (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (G : TypedPairFinitePackets a) (hGB : G.Includes B.packet) (hGF : G.facts.Finite)
    (hPlaced : G.stableVertex P S k r b ((F b).perm r i) J)
    (lower : ∀ p∈B.lowerPorts z b q r hr J,
      occurrenceReadRaw P S k x (.bit b q r hr i p.1)=p.2)
    (upper : ∀ (t : Rank a) (ht : r.1+1=t.1),∀ p∈B.upperPorts z b r t ht J,
      occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2) :
    PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}) := by
  let d₀ : PrintedRawPairSource := ⟨b,r,J⟩
  let p : Bool→Rank a→ℕ→ℕ := fun c u j=>
    if (⟨c,u,j⟩ : PrintedRawPairSource)=d₀ then i else B.pick c u j
  have pOld (c : Bool) (u : Rank a) (j : ℕ) (hm : (⟨c,u,j⟩ : PrintedRawPairSource)∈A) :
      p c u j=B.pick c u j := by
    apply ite_eq_right
    intro he
    apply hFresh
    change d₀∈A
    rw [←he]
    exact hm
  have pNew : p b r J=i := ite_eq_left rfl
  apply B.extendWithNewChecks G hGB hGF p
  · intro c u j hj
    rcases old_or_fresh _ hj with hj|he
    · rw [pOld c u j hj]
      exact B.packet.stableVertex_mono G hGB P S k u c _ _ (B.placed c u j hj)
    · obtain ⟨ec,eu,ej⟩ := PrintedRawPairSource.mk.inj he
      subst c u j
      simpa only [pNew] using hPlaced
  · intro c R hR hReady hNot
    have noSuccLimit : ¬ IsSuccLimit r.1 := by
      rw [←hr]
      exact Order.not_isSuccLimit_add_one _
    have noZero : r.1≠0 := by
      rw [←hr]
      exact (lt_of_le_of_lt ((show 0≤q.1 from bot_le)) (lt_add_one q.1)).ne'
    cases R with
    | base u hu l j n v =>
      have h := hReady (u,j) (by simp [PrintedRawFiniteRead.targetSlots])
      rcases old_or_fresh _ h with hj|he
      · exact (hNot (by simpa [PrintedRawFiniteRead.targetSlots] using hj)).elim
      · obtain ⟨_,e,_⟩ := PrintedRawPairSource.mk.inj he
        exact (noZero (e.symm ▸ hu)).elim
    | path d hd l j n u m =>
      have h := hReady (d,j) (by simp [PrintedRawFiniteRead.targetSlots])
      rcases old_or_fresh _ h with hj|he
      · have hm := hOldPaths c d hd l j n u m hR hj
        apply (hNot ?_).elim
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hm'
        on_goal 2 => obtain rfl := List.mem_singleton.mp hm'
        · exact hj
        · exact hm
      · obtain ⟨_,e,_⟩ := PrintedRawPairSource.mk.inj he
        exact (noSuccLimit (e ▸ hd)).elim
    | bit v u h l j n m f =>
      have hJ := old_or_fresh (⟨c,u,j⟩ : PrintedRawPairSource) (hReady (u,j) (by simp [PrintedRawFiniteRead.targetSlots]))
      have hM := old_or_fresh (⟨c,v,m⟩ : PrintedRawPairSource) (hReady (v,m) (by simp [PrintedRawFiniteRead.targetSlots]))
      rcases hJ with hJ|eJ
      · rcases hM with hM|eM
        · apply (hNot ?_).elim
          intro d hd
          rcases List.mem_cons.mp hd with rfl|hm'
          · exact hJ
          · obtain rfl := List.mem_singleton.mp hm'
            exact hM
        · obtain ⟨ec,ev,em⟩ := PrintedRawPairSource.mk.inj eM
          subst c v m
          have hWant : occurrenceReadRaw P S k z (.bit b r u h j J)=f := hZ b _ hR
          have hScore := upper u h _ (B.upperPorts_mem z b r u h J j hJ)
          change occurrenceReadRaw P S k x (.bit b r u h (p b u j) (p b r J))=f
          rw [pNew,pOld b u j hJ]
          exact hScore.trans hWant
      · obtain ⟨ec,eu,ej⟩ := PrintedRawPairSource.mk.inj eJ
        subst c u j
        have ev : v=q := occurrencePredUnique h hr
        subst v
        rcases hM with hM|eM
        · have hWant : occurrenceReadRaw P S k z (.bit b q r hr J m)=f := hZ b _ hR
          have hScore := lower _ (B.lowerPorts_mem z b q r hr J m hM)
          change occurrenceReadRaw P S k x (.bit b q r hr (p b r J) (p b q m))=f
          rw [pNew,pOld b q m hM]
          exact hScore.trans hWant
        · obtain ⟨_,e,_⟩ := PrintedRawPairSource.mk.inj eM
          exact ((lt_add_one q.1).ne ((hr.trans (congrArg Subtype.val e).symm).symm)).elim

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.addOrdinarySuccessorPorts


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A class action records ONE new fact, not a whole member roster.
For a singleton incident side that fact already fixes its forced
vertex. Keeping the exact fact is what later member actions read. -/
theorem TypedPairFinitePackets.installFirstClass_exact_fact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1)
    (b : Bool) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 b (p.parent i) (p.parent j))
    (hKind : (P.firstClassKey S k r hr b i).2.1=(P.firstClassKey S k r hr b j).2.1)
    (hFresh : let c : PrintedLocalMatchCell a :=
        .firstClass (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1
      (P.firstClassKey S k r hr b i).2.2∉(B.cell c).domain ∧
      (P.firstClassKey S k r hr b j).2.2∉(B.cell c).range) :
    let c : PrintedLocalMatchCell a :=
      .firstClass (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1
    let m := (P.firstClassKey S k r hr b i).2.2
    let n := (P.firstClassKey S k r hr b j).2.2
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      C.facts=insert (c,m,n) B.facts ∧ (m,n)∈(C.cell c).graph ∧
      C.stableFirstClass P S k r hr b i (P.firstClassKey S k r hr b j) ∧
      ((!(P.privatePart b))=true → C.stableVertex P S k r b i j) := by
  dsimp only
  let c : PrintedLocalMatchCell a := .firstClass (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1
  let m := (P.firstClassKey S k r hr b i).2.2
  let n := (P.firstClassKey S k r hr b j).2.2
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone c m n hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hB c m n hFresh.1 hFresh.2
  have hC : (m,n)∈(C.cell c).graph := B.insertFresh_contains c m n hFresh.1 hFresh.2
  have hS : C.stableFirstClass P S k r hr b i (P.firstClassKey S k r hr b j) :=
    C.stableFirstClass_of_local P S k r hr b i j
      (fun p hp=>B.stableVertex_mono C hBC P S k _ b _ _ (hParent p hp)) hKind hC
  exact ⟨C,hBC,hCF,B.facts_insertFresh c m n hFresh.1 hFresh.2,hC,hS,
    fun h=>C.stableVertex_of_stableSingleton P S k r hr b i j h hS⟩

theorem TypedPairFinitePackets.installExtraClass_exact_fact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+2)
    (b : Bool) (hb : P.extra b=true) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 b (p.parent i) (p.parent j))
    (hFresh : let c : PrintedLocalMatchCell a := .extraClass b (pairRawParentKey P S k r b i)
      (P.extraClassKey S k r hr b hb i).2∉(B.cell c).domain ∧
      (P.extraClassKey S k r hr b hb j).2∉(B.cell c).range) :
    let c : PrintedLocalMatchCell a := .extraClass b (pairRawParentKey P S k r b i)
    let m := (P.extraClassKey S k r hr b hb i).2
    let n := (P.extraClassKey S k r hr b hb j).2
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      C.facts=insert (c,m,n) B.facts ∧ (m,n)∈(C.cell c).graph ∧
      C.stableExtraClass P S k r hr b hb i (P.extraClassKey S k r hr b hb j) := by
  dsimp only
  let c : PrintedLocalMatchCell a := .extraClass b (pairRawParentKey P S k r b i)
  let m := (P.extraClassKey S k r hr b hb i).2
  let n := (P.extraClassKey S k r hr b hb j).2
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone c m n hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hB c m n hFresh.1 hFresh.2
  have hC : (m,n)∈(C.cell c).graph := B.insertFresh_contains c m n hFresh.1 hFresh.2
  exact ⟨C,hBC,hCF,B.facts_insertFresh c m n hFresh.1 hFresh.2,hC,
    C.stableExtraClass_of_local P S k r hr b hb i j
      (fun p hp=>B.stableVertex_mono C hBC P S k _ b _ _ (hParent p hp)) hC⟩

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {P : PairWindowSpec}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

/-- An action fixing only a virtual class does not pick a raw vertex
or create a new score observation on a claimed member. -/
def extendClassOnly (B : PrintedActualChartFiniteState P S k x F W A)
    (C : TypedPairFinitePackets a) (hCB : C.Includes B.packet) (hF : C.facts.Finite) :
    PrintedActualChartFiniteState P S k x F W A :=
  ⟨C,hF,B.pick,fun b r i hi=>B.packet.stableVertex_mono C hCB P S k r b _ _ (B.placed b r i hi),B.scores⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installFirstClass_exact_fact
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installExtraClass_exact_fact

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- One prospective actual class slot can be matched using only
its parent, kind and a fresh class coordinate. The completed
motion moves all common lower scores by their owners; on an
infinite side the notional representative is never installed. -/
theorem printedProspectiveFirstClass_owner_motion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : r.1=k.1+1)
    (gap : PrintedWidthTwo (L:=L) a) (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (b : Bool) (i J : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 b (p.parent i) (p.parent J))
    (hKind : (P.firstClassKey S k r hr b i).2.1=(P.firstClassKey S k r hr b J).2.1)
    (hFresh : let c : PrintedLocalMatchCell a :=
        .firstClass (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1
      (P.firstClassKey S k r hr b i).2.2∉(B.cell c).domain ∧
      (P.firstClassKey S k r hr b J).2.2∉(B.cell c).range) :
    ∃ G : TypedPairFinitePackets a, G.Includes B ∧
      (∀ j m,B.stableVertex P S k k b j m → P.splitCommonRaw S k b m →
        ((⟨b,k,r,hr.symm,i,j⟩ : PrintedChartBitPort a).move (G.installedMotion P S gap k)).owner S P k=
          (⟨b,k,r,hr.symm,J,m⟩ : PrintedChartBitPort a).owner S P k) ∧
      (∀ t (ht : r.1+1=t.1) j m, (!(P.privatePart b))=true → B.stableVertex P S k t b j m →
        ((⟨b,r,t,ht,j,i⟩ : PrintedChartBitPort a).move (G.installedMotion P S gap k)).owner S P k=
          (⟨b,r,t,ht,m,J⟩ : PrintedChartBitPort a).owner S P k) := by
  obtain ⟨G,hGB,_,_,_,hC,hV⟩ := B.installFirstClass_exact_fact hB P S k r hr b i J hParent hKind hFresh
  let M := G.installedMotion P S gap k
  have hClass : P.firstClassKey S k r hr b ((M.side b).perm r i)=P.firstClassKey S k r hr b J :=
    hC G (fun _=>Finset.Subset.refl _)
  refine ⟨G,hGB,?_,?_⟩
  · intro j m hU hm
    exact PrintedChartBitPort.firstClassTrial_lower_owner hr.symm M b i j J m hClass (hU G hGB) hm
  · intro t ht j m hS hU
    exact PrintedChartBitPort.physicalTrial_owner ht M b j i m J (hU G hGB)
      ((hV hS) G (fun _=>Finset.Subset.refl _))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedProspectiveFirstClass_owner_motion


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem PairWindowSpec.all_split_common_on_singleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (b : Bool) (hb : (!(P.privatePart b))=true) (i : ℕ) :
    P.splitCommonRaw S k b i := by
  have hB : P.privatePart b=false := by
    cases h : P.privatePart b <;> simp_all
  rcases h : P.splitDigitRaw S k b i with ⟨(j|j),hj⟩
  · exact ⟨j,congrArg Subtype.val h⟩
  · exact False.elim (Bool.false_ne_true (hB.symm.trans hj))

/-- New first-class action from the literal finite class trial:
try an unused class of the same kind, request all common lower
bits, and request the upper bits of the compelled singleton only
when that side is singleton. The output records the virtual class
for future member trials, even when no raw member has been placed. -/
theorem printedDispatchNewFirstClassExact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : k.1+1=r.1)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hFresh : (!(P.privatePart b))=true → (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : (P.firstClassKey S k r hr.symm b J).2.2∉
      (B.packet.firstClasses ((scheduleNode S r).physicalParentCode w)
        (P.firstClassKey S k r hr.symm b J).2.1).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ i,
      (actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
      (P.firstClassKey S k r hr.symm b ((F b).perm r i)).2.1=
        (P.firstClassKey S k r hr.symm b J).2.1 ∧
      (P.firstClassKey S k r hr.symm b ((F b).perm r i)).2.2∉N ∧
      (∀ n,(⟨b,k,n⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b n →
        occurrenceReadRaw P S k x (.bit b k r hr i (B.pick b k n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J n)) ∧
      ((!(P.privatePart b))=true →
      ∀ t ht, ∀ p∈B.upperPorts (fun d=>P.exactChartDiagram S k d c) b r t ht J,
        occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2)) :
    let D : Finset (PrintedRawPairSource (a:=a)) :=
      if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅
    ∃ (i : ℕ) (B' : PrintedActualChartFiniteState P S k x F W (A∪D)), B'.packet.Includes B.packet ∧
      B'.packet.facts=insert (PrintedLocalMatchCell.firstClass
        (pairRawParentKey P S k r b ((F b).perm r i)) (P.firstClassKey S k r hr.symm b ((F b).perm r i)).2.1,
        (P.firstClassKey S k r hr.symm b ((F b).perm r i)).2.2,
        (P.firstClassKey S k r hr.symm b J).2.2) B.packet.facts ∧
      B'.packet.stableFirstClass P S k r hr.symm b ((F b).perm r i) (P.firstClassKey S k r hr.symm b J) ∧
      (∀ n,(⟨b,k,n⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b n →
        occurrenceReadRaw P S k x (.bit b k r hr i (B.pick b k n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J n)) := by
  dsimp only
  let z := fun d=>P.exactChartDiagram S k d c
  let p := (scheduleNode S r).physicalParentCode w
  let K := (P.firstClassKey S k r hr.symm b J).2.1
  obtain ⟨i,hP,hK,hm,hM,hUpper⟩ := hTrial (B.packet.firstClasses p K).domain
  let v := (F b).perm r i
  have hKey : pairRawParentKey P S k r b v=p :=
    congrArg (scheduleNode S r).physicalParentCode hP
  have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
      B.packet.stableVertex P S k a.rank.1 b (a.parent v) (a.parent J) := by
    intro a ha
    have hs := ((printedDiagramAddressData S).nodeParent r).trans ha
    have he : a.parent v=p := (actualPairRankPosition_parent S P k r b a hs v).symm.trans hKey
    rw [he]
    exact hParent a ha
  obtain ⟨G,hGB,hGF,hFacts,_,hClass,hSingleton⟩ :=
    B.packet.installFirstClass_exact_fact B.finite P S k r hr.symm b v J hp hK
      (by dsimp only; rw [hKey,hK]; exact ⟨hm,hTarget⟩)
  by_cases hs : (!(P.privatePart b))=true
  · rw [ite_eq_left hs]
    have hn : ∀ p∈B.lowerPorts z b k r hr J,
        occurrenceReadRaw P S k x (.bit b k r hr i p.1)=p.2 := by
      intro e he
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp he
      have hn' := (PrintedActualChartFiniteState.mem_oldIndices b k n).mp (Finset.mem_toList.mp hn)
      exact hM n hn' (P.all_split_common_on_singleton S k b hs n)
    exact ⟨i,B.addOrdinarySuccessorPorts z hZ b k r hr J i (hFresh hs) hOldPaths
      G hGB hGF (hSingleton hs) hn (hUpper hs),hGB,hFacts,hClass,hM⟩
  · rw [ite_eq_right hs,Finset.union_empty]
    exact ⟨i,B.extendClassOnly G hGB hGF,hGB,hFacts,hClass,hM⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchNewFirstClassExact


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Record an extra class, including its two-sided singleton
scores, without placing any of its infinitely many members. -/
theorem printedDispatchNewExtraClassExact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : (P.extraClassKey S k r hr b hb J).2∉
      (B.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).range)
    (hTrial : ∀ N : Finset ℕ, ∃ i,
      (actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
      (P.extraClassKey S k r hr b hb ((F b).perm r i)).2∉N ∧
      (∀ n,(⟨b,q,n⟩ : PrintedRawPairSource)∈A → (P.classDigitRaw S k q hq b n).1.1=.twoSided →
        occurrenceReadRaw P S k x (.bit b q r h i (B.pick b q n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J n))) :
    ∃ (i : ℕ) (B' : PrintedActualChartFiniteState P S k x F W A), B'.packet.Includes B.packet ∧
      B'.packet.facts=insert (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b ((F b).perm r i)),
        (P.extraClassKey S k r hr b hb ((F b).perm r i)).2,
        (P.extraClassKey S k r hr b hb J).2) B.packet.facts ∧
      B'.packet.stableExtraClass P S k r hr b hb ((F b).perm r i) (P.extraClassKey S k r hr b hb J) ∧
      (∀ n,(⟨b,q,n⟩ : PrintedRawPairSource)∈A → (P.classDigitRaw S k q hq b n).1.1=.twoSided →
        occurrenceReadRaw P S k x (.bit b q r h i (B.pick b q n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J n)) := by
  let p := (scheduleNode S r).physicalParentCode w
  obtain ⟨i,hP,hm,hM⟩ := hTrial (B.packet.extraClasses b p).domain
  let v := (F b).perm r i
  have hKey : pairRawParentKey P S k r b v=p :=
    congrArg (scheduleNode S r).physicalParentCode hP
  have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
      B.packet.stableVertex P S k a.rank.1 b (a.parent v) (a.parent J) := by
    intro a ha
    have hs := ((printedDiagramAddressData S).nodeParent r).trans ha
    have he : a.parent v=p := (actualPairRankPosition_parent S P k r b a hs v).symm.trans hKey
    rw [he]
    exact hParent a ha
  obtain ⟨G,hGB,hGF,hFacts,_,hClass⟩ :=
    B.packet.installExtraClass_exact_fact B.finite P S k r hr b hb v J hp
      (by dsimp only; rw [hKey]; exact ⟨hm,hTarget⟩)
  exact ⟨i,B.extendClassOnly G hGB hGF,hGB,hFacts,hClass,hM⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchNewExtraClassExact


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

/-- Finite old incidences of a *new class*: common vertices of
the split roster and, only on a singleton side, its actual old
upper neighbors. No member selected on an infinite side is used
as a physical upper endpoint. -/
def printedFirstClassPorts {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (b : Bool)
    (A : Finset (PrintedRawPairSource (a:=a))) : Type (u+1) :=
  (↑(A.filter fun d=>d.side=b ∧ d.rank=k ∧ P.splitCommonRaw S k b d.index)) ⊕
  (↑(A.filter fun d=>d.side=b ∧ r.1+1=d.rank.1 ∧ (!(P.privatePart b))=true))

def printedFirstClassPort {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : k.1+1=r.1) (b : Bool) (A : Finset (PrintedRawPairSource (a:=a)))
    (pick : Rank a→ℕ→ℕ) (i : ℕ) :
    printedFirstClassPorts S P k r b A→PrintedChartBitPort a
  | .inl d => ⟨b,k,r,hr,i,pick k d.val.index⟩
  | .inr d => ⟨b,r,d.val.rank,(Finset.mem_filter.mp d.2).2.2.1,pick d.val.rank d.val.index,i⟩

/-- Exact fresh first-class dispatch using solely its finite
owner-consistent input trial. All requests now descend directly
from the old finite roster and the actual selected center. -/
theorem printedDispatchNewFirstClassExact_from_owner_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : k.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (K : ActiveClassKind P.occurs b)
    (hKind : (P.firstClassKey S k r hr.symm b J).2.1=K.1)
    (hFresh : (!(P.privatePart b))=true → (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : (P.firstClassKey S k r hr.symm b J).2.2∉
      (B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=> i∉(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain)
      (fun i=>printedFirstClassPort S P k r hr b A (B.pick b)
        (printedRawFirstClassSlot S P k r hr.symm b w K i)) x) :
    let D : Finset (PrintedRawPairSource (a:=a)) := if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅
    ∃ (i : ℕ) (C : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W (A∪D)),
      C.packet.Includes B.packet ∧
      C.packet.facts=insert (PrintedLocalMatchCell.firstClass
        (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr.symm b i).2.1,
        (P.firstClassKey S k r hr.symm b i).2.2,
        (P.firstClassKey S k r hr.symm b J).2.2) B.packet.facts ∧
      C.packet.stableFirstClass P S k r hr.symm b i
        (P.firstClassKey S k r hr.symm b J) ∧
      (∀ n,(⟨b,k,n⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b n →
        occurrenceReadRaw P S k x (.bit b k r hr i (B.pick b k n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J n)) := by
  let z := fun d=>P.exactChartDiagram S k d c
  let p := (scheduleNode S r).physicalParentCode w
  let raw := printedRawFirstClassSlot S P k r hr.symm b w K
  let domain := (B.packet.firstClasses p K.1).domain
  let target := printedFirstClassPort S P k r hr b A (fun _ j=>j) J
  have hKeys (i : ℕ) : P.firstClassKey S k r hr.symm b (raw i)=(p,K.1,i) :=
    printedRawFirstClassSlot_class S P k r hr.symm b w K i
  have hPhysicalParent (i : ℕ) : (actualPairRankPosition S P k r b (raw i)).1=w :=
    congrArg Prod.fst ((actualPairRankPosition S P k r b).apply_symm_apply _)
  have hPros (i : ℕ) (hi : i∉domain) :
      ∃ M : P.PhysicalPairMotion S k, ∀ j,
        (((printedFirstClassPort S P k r hr b A (B.pick b) (raw i)) j).move M).owner S P k=
          (target j).owner S P k := by
    have hKey : pairRawParentKey P S k r b (raw i)=p := congrArg Prod.fst (hKeys i)
    have hf : let u : PrintedLocalMatchCell a :=
        (.firstClass (pairRawParentKey P S k r b (raw i)) (P.firstClassKey S k r hr.symm b (raw i)).2.1)
      (P.firstClassKey S k r hr.symm b (raw i)).2.2∉(B.packet.cell u).domain ∧
      (P.firstClassKey S k r hr.symm b J).2.2∉(B.packet.cell u).range := by
      dsimp only
      rw [hKey,hKeys i]
      exact ⟨hi,hTarget⟩
    have hPa (q : ParentSpec r) (hq : (scheduleNode S r).parent=some q) :
        B.packet.stableVertex P S k q.rank.1 b (q.parent (raw i)) (q.parent J) := by
      rw [←actualPairRankPosition_parent S P k r b q
        (((printedDiagramAddressData S).nodeParent r).trans hq) (raw i),hPhysicalParent i]
      exact hParent q hq
    obtain ⟨G,hG,hL,hU⟩ := printedProspectiveFirstClass_owner_motion S P k r hr.symm gap
      B.packet B.finite b (raw i) J hPa (by rw [hKeys i,hKind]) hf
    refine ⟨G.installedMotion P S gap k,?_⟩
    intro e
    cases e with
    | inl d =>
      obtain ⟨hMem,hSide,hRank,hCom⟩ := Finset.mem_filter.mp d.2
      have hx : (⟨b,k,d.val.index⟩ : PrintedRawPairSource (a:=a))∈A := by
        rcases hd : d.val with ⟨side,rank,index⟩
        rw [hd] at hMem hSide hRank
        dsimp only at hSide hRank
        subst side
        subst rank
        simpa only [hd] using hMem
      exact hL (B.pick b k d.val.index) d.val.index (B.placed b k d.val.index hx) hCom
    | inr d =>
      obtain ⟨hMem,hSide,hRank,hOne⟩ := Finset.mem_filter.mp d.2
      have hx : (⟨b,d.val.rank,d.val.index⟩ : PrintedRawPairSource (a:=a))∈A := by
        rcases hd : d.val with ⟨side,rank,index⟩
        rw [hd] at hMem hSide
        dsimp only at hSide
        subst side
        simpa only [hd] using hMem
      exact hU d.val.rank hRank (B.pick b d.val.rank d.val.index) d.val.index hOne
        (B.placed b d.val.rank d.val.index hx)
  have hTrials := printedActualRoleTrial_of_owner_motions
    (fun i : ℕ=>i∉domain) (fun i=>printedFirstClassPort S P k r hr b A (B.pick b) (raw i))
    x hExt z (P.rawPairCompatible_of_chart S k c) target hPros
  apply printedDispatchNewFirstClassExact S P k r hr x _ W A B c hZ b w J hFresh hParent
    (by rw [hKind]; exact hTarget) hOldPaths
  intro N
  obtain ⟨i,_,hi,hPorts⟩ := hTrials N
  refine ⟨raw i,hPhysicalParent i,?_,?_,?_,?_⟩
  · change (P.firstClassKey S k r hr.symm b (raw i)).2.1=(P.firstClassKey S k r hr.symm b J).2.1
    rw [hKeys i,hKind]
  · change (P.firstClassKey S k r hr.symm b (raw i)).2.2∉N
    rw [hKeys i]
    exact hi
  · intro n hn hc
    exact hPorts (.inl ⟨⟨b,k,n⟩,Finset.mem_filter.mpr ⟨hn,rfl,rfl,hc⟩⟩)
  · intro hOne t ht u hu
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
    have hA := (PrintedActualChartFiniteState.mem_oldIndices b t n).mp (Finset.mem_toList.mp hn)
    exact hPorts (.inr ⟨⟨b,t,n⟩,Finset.mem_filter.mpr ⟨hA,rfl,ht,hOne⟩⟩)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchNewFirstClassExact_from_owner_trial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def printedRawExtraClassSlot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (i : ℕ) : ℕ :=
  (actualPairRankPosition S P k r b).symm (w,(printedChildAtExtra P k r b hr hb).symm (i,0))

theorem printedRawExtraClassSlot_class {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (i : ℕ) :
    P.extraClassKey S k r hr b hb (printedRawExtraClassSlot S P k r hr b hb w i)=
      ((scheduleNode S r).physicalParentCode w,i) := by
  let E := actualPairRankPosition S P k r b
  let C := printedChildAtExtra P k r b hr hb
  have hP : E (printedRawExtraClassSlot S P k r hr b hb w i)=(w,C.symm (i,0)) :=
    E.apply_symm_apply _
  have hd : P.extraDigitRaw S k r hr b hb (printedRawExtraClassSlot S P k r hr b hb w i)=(i,0) := by
    change C (E _).2=(i,0)
    rw [hP,Equiv.apply_symm_apply]
  unfold PairWindowSpec.extraClassKey
  rw [hd]
  exact Prod.ext (congrArg (fun p : (scheduleNode S r).physicalParent × (P.childAt k r b).Digit =>
    (scheduleNode S r).physicalParentCode p.1) hP) rfl

def printedExtraClassFiniteLowerPorts {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q : Rank a)
    (hq : q.1=k.1+1) (b : Bool) (A : Finset (PrintedRawPairSource (a:=a))) : Type (u+1) :=
  ↑(A.filter fun d=>d.side=b ∧ d.rank=q ∧ (P.classDigitRaw S k q hq b d.index).1.1=.twoSided)

def printedExtraClassFiniteLowerPort {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (hq : q.1=k.1+1) (h : q.1+1=r.1) (b : Bool) (A : Finset (PrintedRawPairSource (a:=a)))
    (pick : Rank a→ℕ→ℕ) (i : ℕ) (d : printedExtraClassFiniteLowerPorts S P k q hq b A) :
    PrintedChartBitPort a := ⟨b,q,r,h,i,pick q d.val.index⟩

/-- The extra class has no forced physical member. All and only
the old two-sided singleton slots are the extra class's ports,
and never any upper incidence of its arbitrary representative. -/
theorem printedDispatchNewExtraClassExact_from_owner_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (c : P.ExactPairChart S k)
    (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : (P.extraClassKey S k r hr b hb J).2∉
      (B.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).range)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=> i∉(B.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).domain)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b A (B.pick b)
        (printedRawExtraClassSlot S P k r hr b hb w i)) x) :
    ∃ (i : ℕ) (C : PrintedActualChartFiniteState P S k x
        (fun _=>printedIdReindexing (printedDiagramSpec S)) W A),
      C.packet.Includes B.packet ∧
      C.packet.facts=insert (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b i),
        (P.extraClassKey S k r hr b hb i).2,
        (P.extraClassKey S k r hr b hb J).2) B.packet.facts ∧
      C.packet.stableExtraClass P S k r hr b hb i
        (P.extraClassKey S k r hr b hb J) ∧
      (∀ n,(⟨b,q,n⟩ : PrintedRawPairSource)∈A → (P.classDigitRaw S k q hq b n).1.1=.twoSided →
        occurrenceReadRaw P S k x (.bit b q r h i (B.pick b q n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J n)) := by
  let z := fun d=>P.exactChartDiagram S k d c
  let p := (scheduleNode S r).physicalParentCode w
  let raw := printedRawExtraClassSlot S P k r hr b hb w
  let domain := (B.packet.extraClasses b p).domain
  let target := printedExtraClassFiniteLowerPort S P k q r hq h b A (fun _ j=>j) J
  have hKeys (i : ℕ) : P.extraClassKey S k r hr b hb (raw i)=(p,i) :=
    printedRawExtraClassSlot_class S P k r hr b hb w i
  have hPhysicalParent (i : ℕ) : (actualPairRankPosition S P k r b (raw i)).1=w :=
    congrArg Prod.fst ((actualPairRankPosition S P k r b).apply_symm_apply _)
  have hPros (i : ℕ) (hi : i∉domain) :
      ∃ M : P.PhysicalPairMotion S k, ∀ d,
        (((printedExtraClassFiniteLowerPort S P k q r hq h b A (B.pick b) (raw i)) d).move M).owner S P k=
          (target d).owner S P k := by
    have hKey : pairRawParentKey P S k r b (raw i)=p := congrArg Prod.fst (hKeys i)
    have hf : let u : PrintedLocalMatchCell a := .extraClass b (pairRawParentKey P S k r b (raw i))
      (P.extraClassKey S k r hr b hb (raw i)).2∉(B.packet.cell u).domain ∧
      (P.extraClassKey S k r hr b hb J).2∉(B.packet.cell u).range := by
      dsimp only
      rw [hKey,hKeys i]
      exact ⟨hi,hTarget⟩
    have hPa (t : ParentSpec r) (ht : (scheduleNode S r).parent=some t) :
        B.packet.stableVertex P S k t.rank.1 b (t.parent (raw i)) (t.parent J) := by
      rw [←actualPairRankPosition_parent S P k r b t
        (((printedDiagramAddressData S).nodeParent r).trans ht) (raw i),hPhysicalParent i]
      exact hParent t ht
    obtain ⟨G,hGB,_,_,_,hC⟩ := B.packet.installExtraClass_exact_fact B.finite P S k r hr b hb
      (raw i) J hPa hf
    let M := G.installedMotion P S gap k
    refine ⟨M,?_⟩
    intro d
    obtain ⟨hMem,hSide,hRank,hCom⟩ := Finset.mem_filter.mp d.2
    have hx : (⟨b,q,d.val.index⟩ : PrintedRawPairSource (a:=a))∈A := by
      rcases hd : d.val with ⟨side,rank,index⟩
      rw [hd] at hMem hSide hRank
      dsimp only at hSide hRank
      subst side
      subst rank
      simpa only [hd] using hMem
    exact PrintedChartBitPort.extraClassTrial_lower_owner hq hr h M b hb (raw i)
      (B.pick b q d.val.index) J d.val.index (hC G (fun _=>Finset.Subset.refl _))
      (B.placed b q d.val.index hx G hGB) hCom
  have hTrials := printedActualRoleTrial_of_owner_motions
    (fun i : ℕ=>i∉domain) (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b A (B.pick b) (raw i))
    x hExt z (P.rawPairCompatible_of_chart S k c) target hPros
  apply printedDispatchNewExtraClassExact S P k q r hq hr h x _ W A B c b hb w J hParent hTarget
  intro N
  obtain ⟨i,_,hi,hPorts⟩ := hTrials N
  refine ⟨raw i,hPhysicalParent i,?_,?_⟩
  · change (P.extraClassKey S k r hr b hb (raw i)).2∉N
    rw [hKeys i]
    exact hi
  · intro n hn hc
    exact hPorts ⟨⟨b,q,n⟩,Finset.mem_filter.mpr ⟨hn,rfl,rfl,hc⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchNewExtraClassExact_from_owner_trial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem principal_side_unique
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (hs : d.side=e.side)
    (h : principal S P k d=principal S P k e) : d=e := by
  have hR : d.rank=e.rank := (principal_rank S P k d).symm.trans
    ((congrArg rank h).trans (principal_rank S P k e))
  rcases d with ⟨b,r,i⟩
  rcases e with ⟨b',r',j⟩
  change b=b' at hs
  change r=r' at hR
  subst b' r'
  by_cases g : r.1=k.1+1 ∧ (!(P.privatePart b))=true
  · simp only [principal,dite_eq_left g,firstDemand] at h
    have hK : P.firstClassKey S k r g.1 b i=P.firstClassKey S k r g.1 b j := by
      injection h
    exact congrArg (fun x=> (⟨b,r,x⟩ : PrintedRawPairSource)) (P.firstClassKey_singleton_injective S k r g.1 b g.2 hK)
  · simp only [principal,dite_eq_right g] at h
    have hK : P.vertexOwner S k r b i=P.vertexOwner S k r b j := by
      injection h
    exact congrArg (fun x=> (⟨b,r,x⟩ : PrintedRawPairSource)) (P.vertexOwner_injectiveOnSide S k r b hK)

theorem principal_first_singleton
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (d : PrintedRawPairSource (a:=a)) (K : PrintedFirstClassKey)
    (h : principal S P k d=.first r K) :
    (!(P.privatePart d.side))=true := by
  by_contra! hn
  have H : ¬(d.rank.1=k.1+1 ∧ (!(P.privatePart d.side))=true) := fun e=>hn e.2
  rw [principal,dite_eq_right H] at h
  cases h

theorem principal_first_unique
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (K : PrintedFirstClassKey)
    (hD : principal S P k d=.first r K) (hE : principal S P k e=.first r K) :
    d=e := by
  apply principal_side_unique S P k d e _ (hD.trans hE.symm)
  have hd := principal_first_singleton S P k r d K hD
  have he := principal_first_singleton S P k r e K hE
  cases hd' : d.side <;> cases he' : e.side <;> try rfl
  all_goals
    rw [hd'] at hd
    rw [he'] at he
    rcases P.distinct with h|h <;> simp_all

theorem principal_ne_extra
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (d : PrintedRawPairSource (a:=a)) (b : Bool) (K : ℕ×ℕ) :
    principal S P k d≠.extra r b K := by
  unfold principal firstDemand
  split_ifs <;> intro h <;> cases h

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.principal_first_unique
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.principal_ne_extra


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

def sourceParent (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (b : Bool) (r : Rank a) (j : ℕ) : (scheduleNode S r).physicalParent :=
  (actualPairRankPosition S P k r b (((C.packet.installedReindex P S k b).perm r).symm j)).1

theorem sourceParent_held (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (b : Bool) (r : Rank a) (j : ℕ)
    (hJ : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.R) (hr : (T.order.get n).rank=r)
    (p : ParentSpec r) (hp : (scheduleNode S r).parent=some p) :
    C.packet.stableVertex P S k p.rank.1 b
      ((scheduleNode S r).physicalParentCode (T.sourceParent C b r j)) (p.parent j) := by
  let G := C.packet.installedReindex P S k b
  let i := (G.perm r).symm j
  have hP := T.parentClosed ⟨b,r,j⟩ hJ p hp
  have hRank : p.rank.1.1<(T.order.get n).rank.1 := hr.symm ▸ p.rank.2
  have hA := T.active_of_earlier_rank ⟨b,p.rank.1,p.parent j⟩ hP n hRank
  have hs := ((printedDiagramAddressData S).nodeParent r).trans hp
  have he : (scheduleNode S r).physicalParentCode (T.sourceParent C b r j)=p.parent i :=
    actualPairRankPosition_parent S P k r b p hs i
  have hh : p.parent i=C.pick b p.rank.1 (p.parent j) := by
    apply (G.perm p.rank.1).injective
    rw [←G.parent r p hs i,show G.perm r i=j from (G.perm r).apply_symm_apply j]
    exact (C.placed b p.rank.1 (p.parent j) hA C.packet (fun _=>Finset.Subset.refl _)).symm
  rw [he,hh]
  exact C.placed b p.rank.1 (p.parent j) hA

private def castRoster {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)}
    (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W E := h ▸ C

private theorem castRoster_packet {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    (castRoster h C).packet=C.packet := by subst E; rfl

/-- A fresh first-class action, once its actual finite local trial is
available. The physical action contains the exact singleton fiber, if any. -/
theorem stage_newFirst (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : k.1+1=r.1) (key : PrintedFirstClassKey)
    (hN : T.order.get n=.first r key)
    (b : Bool) (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hKey : P.firstClassKey S k r hr.symm b J=key)
    (hFiber : T.R.filter (fun d=>principal S P k d=.first r key)=
      if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅)
    (hFresh : (!(P.privatePart b))=true → (⟨b,r,J⟩ : PrintedRawPairSource)∉T.active n.1)
    (hTarget : (P.firstClassKey S k r hr.symm b J).2.2∉
      (C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))
        (P.firstClassKey S k r hr.symm b J).2.1).range)
    (hExt : let K := (P.classDigitRaw S k r hr.symm b J).1
      PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
        (fun i : ℕ=>i∉(C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) K.1).domain)
        (fun i=>printedFirstClassPort S P k r hr b (T.active n.1) (C.pick b)
          (printedRawFirstClassSlot S P k r hr.symm b (T.sourceParent C b r J) K i)) x) :
    ∃ (i : ℕ) (D : T.Stage (n.1+1)), D.packet.Includes C.packet ∧
      D.packet.facts=insert (PrintedLocalMatchCell.firstClass
        (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr.symm b i).2.1,
        (P.firstClassKey S k r hr.symm b i).2.2,
        (P.firstClassKey S k r hr.symm b J).2.2) C.packet.facts ∧ Nonempty (T.FirstMemo D r key) := by
  let K := (P.classDigitRaw S k r hr.symm b J).1
  let w := T.sourceParent C b r J
  let R : Finset (PrintedRawPairSource (a:=a)) := if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅
  have hRank : (T.order.get n).rank=r := congrArg rank hN
  obtain ⟨i,E,hEC,hExact,hClass,hScore⟩ := printedDispatchNewFirstClassExact_from_owner_trial S P k r hr gap x T.W
    (T.active n.1) C T.center T.centerReads b w J K rfl hFresh
    (T.sourceParent_held n C b r J hJ hRank) hTarget (T.active_path_rungs n.1) hExt
  have hEq : T.active n.1 ∪ R=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN,hFiber]
    rfl
  let D : T.Stage (n.1+1) := castRoster hEq E
  have hP : D.packet=E.packet := castRoster_packet hEq E
  have hDC : D.packet.Includes C.packet := by rwa [hP]
  refine ⟨i,D,hDC,?_,⟨⟨hr.symm,b,i,J,hKey,?_,?_⟩⟩⟩
  · rwa [hP]
  · rw [hP,←hKey]
    exact hClass
  · intro m hm hC
    have hk : k.1<(T.order.get n).rank.1 := (lt_add_one k.1).trans_eq
      (hr.trans (congrArg Subtype.val hRank).symm)
    have hOld := (T.mem_active_iff_of_lower n ⟨b,k,m⟩ hk).mp hm
    have hp := C.picked_eq_of_retained_packet D.packet hDC b k m (D.pick b k m) hOld (D.placed b k m hm)
    rw [hp]
    exact hScore m hOld hC

theorem stage_newExtra (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hB : P.extra b=true) (key : PrintedExtraClassKey)
    (hN : T.order.get n=.extra r b key)
    (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hKey : P.extraClassKey S k r hr b hB J=key)
    (hTarget : (P.extraClassKey S k r hr b hB J).2∉
      (C.packet.extraClasses b ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).range)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.extraClasses b ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).domain)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b (T.active n.1) (C.pick b)
        (printedRawExtraClassSlot S P k r hr b hB (T.sourceParent C b r J) i)) x) :
    ∃ (i : ℕ) (D : T.Stage (n.1+1)),D.packet.Includes C.packet ∧
      D.packet.facts=insert (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b i),
        (P.extraClassKey S k r hr b hB i).2,
        (P.extraClassKey S k r hr b hB J).2) C.packet.facts ∧ Nonempty (T.ExtraMemo D r b key) := by
  let w := T.sourceParent C b r J
  have hRank : (T.order.get n).rank=r := congrArg rank hN
  obtain ⟨i,E,hEC,hExact,hClass,hScore⟩ := printedDispatchNewExtraClassExact_from_owner_trial S P k q r hq hr h gap x T.W
    (T.active n.1) C T.center b hB w J (T.sourceParent_held n C b r J hJ hRank) hTarget hExt
  have hEq : T.active n.1=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN]
    have hf : T.R.filter (fun d=>principal S P k d=.extra r b key)=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun d hd=>
        principal_ne_extra S P k r d b key (Finset.mem_filter.mp hd).2)
    rw [hf,Finset.union_empty]
    rfl
  let D : T.Stage (n.1+1) := castRoster hEq E
  have hP : D.packet=E.packet := castRoster_packet hEq E
  have hDC : D.packet.Includes C.packet := by rwa [hP]
  refine ⟨i,D,hDC,?_,⟨⟨q,hq,hr,h,hB,i,J,hKey,?_,?_⟩⟩⟩
  · rwa [hP]
  · rw [hP,←hKey]
    exact hClass
  · intro m hm hC
    have hOld : (⟨b,q,m⟩ : PrintedRawPairSource)∈T.active n.1 := hEq.symm ▸ hm
    have hp := C.picked_eq_of_retained_packet D.packet hDC b q m (D.pick b q m) hOld (D.placed b q m hm)
    rw [hp]
    exact hScore m hOld hC

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_newFirst
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_newExtra
