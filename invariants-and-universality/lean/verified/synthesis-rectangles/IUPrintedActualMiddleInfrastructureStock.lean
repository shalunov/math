import IUPrintedLegalFiniteStageInfrastructureStock
universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

theorem RawReindexing.map_eq_below_fixed_perms {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : RawReindexing D) (k r : Rank a) (h : r.1<k.1)
    (hf : ∀ q : Rank a,q.1<k.1→F.perm q=Equiv.refl ℕ) (x : Diagram D) :
    F.map x r=x r := by
  funext i
  change F.entry r (D.shape r) rfl (x r ((F.perm r).symm i))=x r i
  rw [hf r h]
  have hEntry (sh : Shape r) (e : D.shape r=sh) (v : sh.Entry) : F.entry r sh e v=v := by
    cases sh with
    | base => rfl
    | successor p _ _ =>
      funext n
      change v ((F.perm p.1).symm n)=v n
      rw [hf p.1 (p.2.trans h)]
      rfl
    | limit hl l co =>
      funext n
      have H := F.path r hl l co e v n
      rw [hf (l n).1 ((l n).2.trans h)] at H
      change prefixRead n (co n) (F.paths r hl l co e v)=prefixRead n (co n) v at H
      unfold prefixRead at H
      exact congrFun ((co n).injective H) ⟨n,Nat.lt_succ_self _⟩
  exact hEntry _ rfl _

/-- The space of actual compatible pairs over ONE raw middle.
Only existence/genericity of its legal finite-extension points
must be proved separately; no open projection onto either pair
chart is asserted. -/
abbrev CommonMiddleWindow.ActualAmalgam {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :=
  {p : U.leftPair.ExactPairChart S k × U.rightPair.ExactPairChart S k //
    (U.switchWholeTower S k).map (U.leftPair.exactChartDiagram S k true p.1)=
      U.rightPair.exactChartDiagram S k false p.2}

theorem CommonMiddleWindow.actualAmalgam_closed {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :
    IsClosed {p : U.leftPair.ExactPairChart S k × U.rightPair.ExactPairChart S k |
      (U.switchWholeTower S k).map (U.leftPair.exactChartDiagram S k true p.1)=
        U.rightPair.exactChartDiagram S k false p.2} :=
  isClosed_eq
    ((U.switchWholeTower S k).mapContinuous.comp
      ((U.leftPair.exactChartDiagram_continuous S k true).comp continuous_fst))
    ((U.rightPair.exactChartDiagram_continuous S k false).comp continuous_snd)

instance CommonMiddleWindow.actualAmalgam_polish {L : LadderSystem.{u}} {a : Ordinal.{u}}
    [Countable (Rank a)] (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :
    PolishSpace (U.ActualAmalgam S k) := by
  let := U.leftPair.exactPairChart_polish S k
  let := U.rightPair.exactPairChart_polish S k
  exact (U.actualAmalgam_closed S k).polishSpace

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {U : CommonMiddleWindow} {k : Rank a}

def leftEndpoint (p : U.ActualAmalgam S k) : Diagram (printedDiagramSpec S) :=
  U.leftPair.exactChartDiagram S k false p.1.1

def rightEndpoint (p : U.ActualAmalgam S k) : Diagram (printedDiagramSpec S) :=
  U.rightPair.exactChartDiagram S k true p.1.2

theorem endpoints_agree_raw_below (p : U.ActualAmalgam S k) (r : Rank a) (hr : r.1<k.1) :
    (leftEndpoint p) r=(rightEndpoint p) r := by
  let M := U.switchWholeTower S k
  let ld := U.leftPair.exactChartDiagram S k true p.1.1
  let rd := U.rightPair.exactChartDiagram S k false p.1.2
  have hL : (leftEndpoint p) r=ld r :=
    U.leftPair.chartDiagram_prefixData S k false true (U.leftPair.exactChartFill S k p.1.1) r hr
  have hR : rd r=(rightEndpoint p) r :=
    U.rightPair.chartDiagram_prefixData S k false true (U.rightPair.exactChartFill S k p.1.2) r hr
  have hM : M.map ld r=ld r :=
    M.map_eq_below_fixed_perms k r hr (fun q hq=>U.switchWholeTower_perm_belowSplit S k q hq) ld
  exact hL.trans (hM.symm.trans ((congrFun p.2 r).trans hR))

def independentEndpointView (p : U.ActualAmalgam S k) : IndependentPairData (printedDiagramSpec S) k.1 :=
  let E := rawPrefixSuffix (printedDiagramSpec S) k.1
  ((E (leftEndpoint p)).1,(E (leftEndpoint p)).2,(E (rightEndpoint p)).2)

theorem independentEndpointView_reads (p : U.ActualAmalgam S k) :
    IndependentPairData.left (independentEndpointView p)=(leftEndpoint p) ∧ IndependentPairData.right (independentEndpointView p)=(rightEndpoint p) := by
  let E := rawPrefixSuffix (printedDiagramSpec S) k.1
  have he : (E (leftEndpoint p)).1=(E (rightEndpoint p)).1 := by
    funext r
    exact endpoints_agree_raw_below p r.1 r.2
  constructor
  · change E.symm ((E (leftEndpoint p)).1,(E (leftEndpoint p)).2)=leftEndpoint p
    have h : ((E (leftEndpoint p)).1,(E (leftEndpoint p)).2)=E (leftEndpoint p) := Prod.ext rfl rfl
    rw [h,E.symm_apply_apply]
  · change E.symm ((E (leftEndpoint p)).1,(E (rightEndpoint p)).2)=rightEndpoint p
    rw [he]
    have h : ((E (rightEndpoint p)).1,(E (rightEndpoint p)).2)=E (rightEndpoint p) := Prod.ext rfl rfl
    rw [h,E.symm_apply_apply]

theorem independentEndpointView_continuous :
    Continuous (independentEndpointView : U.ActualAmalgam S k→IndependentPairData (printedDiagramSpec S) k.1) := by
  let E := rawPrefixSuffix (printedDiagramSpec S) k.1
  have hL : Continuous (fun p : U.ActualAmalgam S k=>E (leftEndpoint p)) :=
    E.continuous.comp ((U.leftPair.exactChartDiagram_continuous S k false).comp
      (continuous_fst.comp continuous_subtype_val))
  have hR : Continuous (fun p : U.ActualAmalgam S k=>E (rightEndpoint p)) :=
    E.continuous.comp ((U.rightPair.exactChartDiagram_continuous S k true).comp
      (continuous_snd.comp continuous_subtype_val))
  exact (continuous_fst.comp hL).prodMk ((continuous_snd.comp hL).prodMk (continuous_snd.comp hR))

/-- The literal outer transitivity step uses separate complete motions
for the two adjacent charts and for the independent endpoints. The
middle switch is a fourth motion; no projection is used to transfer
an arbitrary comeager event. -/
theorem noReindexedAmalgamConflict (p : U.ActualAmalgam S k)
    (E : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : Equivalence E)
    (hExt : ∀ x y,Prefix (printedDiagramSpec S) a x y→E x y)
    (l r e : Bool→RawReindexing (printedDiagramSpec S))
    (hL : E ((l false).map (U.leftPair.exactChartDiagram S k false p.1.1))
      ((l true).map (U.leftPair.exactChartDiagram S k true p.1.1)))
    (hR : E ((r false).map (U.rightPair.exactChartDiagram S k false p.1.2))
      ((r true).map (U.rightPair.exactChartDiagram S k true p.1.2)))
    (hN : ¬ E ((e false).map (IndependentPairData.left (independentEndpointView p)))
      ((e true).map (IndependentPairData.right (independentEndpointView p)))) : False := by
  have inv (F G : RawReindexing (printedDiagramSpec S)) (x y : Diagram (printedDiagramSpec S)) :
      E (F.map x) (G.map y) ↔ E x y := by
    have hx := hExt _ _ (F.prefixRelated x a)
    have hy := hExt _ _ (G.prefixRelated y a)
    exact ⟨fun h=>hE.trans hx (hE.trans h (hE.symm hy)),
      fun h=>hE.trans (hE.symm hx) (hE.trans h hy)⟩
  have hm := hExt _ _ (U.switchWholeTower_samePrefix S k (U.leftPair.exactChartDiagram S k true p.1.1))
  change E (U.leftPair.exactChartDiagram S k true p.1.1)
      ((U.switchWholeTower S k).map (U.leftPair.exactChartDiagram S k true p.1.1)) at hm
  rw [p.2] at hm
  apply hN
  apply (inv (e false) (e true) _ _).mpr
  rw [(independentEndpointView_reads p).1,(independentEndpointView_reads p).2]
  exact hE.trans ((inv (l false) (l true) _ _).mp hL)
    (hE.trans hm ((inv (r false) (r true) _ _).mp hR))

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.independentEndpointView_reads
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.independentEndpointView_continuous

#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.noReindexedAmalgamConflict

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

def printedDefaultEntry {a : Ordinal.{u}} {r : Rank a} (s : Shape r) : s.Entry :=
  match s with
  | .base _ => fun _=>false
  | .successor .. => fun _=>false
  | .limit .. => fun _=>0

def printedDefaultDiagram {a : Ordinal.{u}} (D : DiagramSpec a) : Diagram D :=
  fun r _=>printedDefaultEntry (D.shape r)

theorem RawReindexing.defaultDiagram_row_constant {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : RawReindexing D) (r : Rank a) (i j : ℕ) :
    F.map (printedDefaultDiagram D) r i=F.map (printedDefaultDiagram D) r j := rfl

theorem rawPairCompatible_of_constant_rows_bits {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (x : Diagram (printedDiagramSpec S))
    (hr : ∀ r i j,x r i=x r j)
    (hb : ∀ s q r h i j,occurrenceReadRaw P S k (fun _=>x) (.bit s q r h i j)=false) :
    P.PhysicalPairCompatible S k (fun _=>x) := by
  intro U V he
  cases U with
  | base b r hr₀ i =>
    cases V with
    | base c t ht j =>
      have er : r=t := (PrintedPairOwner.base.inj he).1
      subst t
      have hE : congrArg PrintedPairOwner.Fibre he = (rfl : PrintedCantor=PrintedCantor) := Subsingleton.elim _ _
      rw [occurrenceReadRaw_base P S k _ b r hr₀ i (shape_at_base ((printedDiagramSpec S).shape r) hr₀),
          occurrenceReadRaw_base P S k _ c r hr₀ j (shape_at_base ((printedDiagramSpec S).shape r) hr₀)]
      exact (congrArg (fun e : PrintedCantor=PrintedCantor=>
        Eq.mp e (Eq.mp (congrArg Shape.Entry (shape_at_base ((printedDiagramSpec S).shape r) hr₀))
          (x r i))) hE).trans
        (congrArg (fun v=>Eq.mp (congrArg Shape.Entry (shape_at_base ((printedDiagramSpec S).shape r) hr₀)) v)
          (hr r i j))
    | path | bit => cases he
  | path b r hr₀ i =>
    cases V with
    | path c t ht j =>
      have er : r=t := (PrintedPairOwner.path.inj he).1
      subst t
      have hE : congrArg PrintedPairOwner.Fibre he = (rfl : (ℕ→ℕ)=(ℕ→ℕ)) := Subsingleton.elim _ _
      rw [occurrenceReadRaw_path P S k _ b r hr₀ i _ _ (scheduleShape_limit S r hr₀),
          occurrenceReadRaw_path P S k _ c r hr₀ j _ _ (scheduleShape_limit S r hr₀)]
      exact (congrArg (fun e : (ℕ→ℕ)=(ℕ→ℕ)=>
        Eq.mp e (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr₀)) (x r i))) hE).trans
        (congrArg (fun v=>Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr₀)) v) (hr r i j))
    | base | bit => cases he
  | bit b q r hr₀ i j =>
    cases V with
    | bit c q' t ht l m =>
      have hE : congrArg PrintedPairOwner.Fibre he = (rfl : Bool=Bool) := Subsingleton.elim _ _
      have h0 := hb b q r hr₀ i j
      have h1 := hb c q' t ht l m
      exact (congrArg (fun e : Bool=Bool=>Eq.mp e
        (occurrenceReadRaw P S k (fun _=>x) (.bit b q r hr₀ i j))) hE).trans (h0.trans h1.symm)
    | base | path => cases he

theorem RawReindexing.defaultDiagram_all_bits {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : RawReindexing (printedDiagramSpec S)) (b : Bool) (q r : Rank a) (h : q.1+1=r.1)
    (i j : ℕ) :
    occurrenceReadRaw P S k (fun _=>F.map (printedDefaultDiagram (printedDiagramSpec S)))
      (.bit b q r h i j)=false := by
  obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [occurrenceReadRaw_bit P S k _ b r ⟨q,hq⟩ h i j p e,F.defaultDiagram_row_constant r i (F.perm r i),F.cast_map_entry r _ e]
  have defaultCast (c : Shape r) (ec : (printedDiagramSpec S).shape r=c) (v : ℕ) :
      Eq.mp (congrArg Shape.Entry ec) (printedDefaultDiagram (printedDiagramSpec S) r v)=
        printedDefaultEntry c := by subst c;rfl
  rw [defaultCast _ e _]
  rfl

theorem CommonMiddleWindow.actualAmalgam_nonempty {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :
    Nonempty (U.ActualAmalgam S k) := by
  let F := U.switchWholeTower S k
  let I := (F.after F.inverse)
  let d := printedDefaultDiagram (printedDiagramSpec S)
  have hF : I.map d=d := (F.after_map F.inverse d).trans (F.mapInverse d)
  have hL : U.leftPair.PhysicalPairCompatible S k (fun _=>d) := by
    rw [←hF]
    exact rawPairCompatible_of_constant_rows_bits U.leftPair S k _ (I.defaultDiagram_row_constant)
      (I.defaultDiagram_all_bits U.leftPair S k)
  have hR : U.rightPair.PhysicalPairCompatible S k (fun _=>F.map d) :=
    rawPairCompatible_of_constant_rows_bits U.rightPair S k _ (F.defaultDiagram_row_constant)
      (F.defaultDiagram_all_bits U.rightPair S k)
  let x := U.leftPair.chartFromCompatible S k (fun _=>d)
  let y := U.rightPair.chartFromCompatible S k (fun _=>F.map d)
  refine ⟨⟨(x,y),?_⟩⟩
  change F.map (U.leftPair.exactChartDiagram S k true x)=U.rightPair.exactChartDiagram S k false y
  rw [U.leftPair.chartFromCompatible_reads S k _ hL,U.rightPair.chartFromCompatible_reads S k _ hR]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualAmalgam_nonempty

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

/-- pair, side, upper slot, lower slot, all at one actual adjacency. -/
abbrev BitSite := Bool×Bool×ℕ×ℕ

def bitSiteOwner (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) (s : BitSite) : Bool×PrintedPairBitOwner :=
  (s.1,(U.endpointPair s.1).bitOwner S k q r (printedPairEdgeMode k q r h) s.2.1 s.2.2.1 s.2.2.2)

def bitSiteStep (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) (s t : BitSite) : Prop :=
  U.bitSiteOwner S k q r h s=U.bitSiteOwner S k q r h t ∨
    ∃ i j : ℕ,s=(false,true,i,j) ∧
      t=(true,false,(U.switchWholeTower S k).perm r i,(U.switchWholeTower S k).perm q j)

abbrev BitQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) := Quot (U.bitSiteStep S k q r h)

abbrev GlobalBits (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :=
  ∀ q r h,U.BitQuotient S k q r h→Bool

def GlobalBits.atSite {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (B : U.GlobalBits S k) (q r : Rank a) (h : q.1+1=r.1) (s : BitSite) : Bool :=
  B q r h (Quot.mk _ s)

theorem GlobalBits.equalOwners {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (B : U.GlobalBits S k) (q r : Rank a) (h : q.1+1=r.1) (s t : BitSite)
    (he : U.bitSiteOwner S k q r h s=U.bitSiteOwner S k q r h t) :
    GlobalBits.atSite B q r h s=GlobalBits.atSite B q r h t :=
  congrArg (B q r h) (Quot.sound (Or.inl he))

theorem GlobalBits.middleSwitch {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (B : U.GlobalBits S k) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) :
    GlobalBits.atSite B q r h (false,true,i,j)=
      GlobalBits.atSite B q r h
        (true,false,(U.switchWholeTower S k).perm r i,(U.switchWholeTower S k).perm q j) :=
  congrArg (B q r h) (Quot.sound (Or.inr ⟨i,j,rfl,rfl⟩))

def amalgamBitRead {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (p : U.ActualAmalgam S k) (q r : Rank a) (h : q.1+1=r.1) (s : BitSite) : Bool :=
  match s with
  | (false,b,i,j) => occurrenceReadRaw U.leftPair S k
      (fun b=>U.leftPair.exactChartDiagram S k b p.1.1) (.bit b q r h i j)
  | (true,b,i,j) => occurrenceReadRaw U.rightPair S k
      (fun b=>U.rightPair.exactChartDiagram S k b p.1.2) (.bit b q r h i j)

theorem amalgamBitRead_sameOwner {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (p : U.ActualAmalgam S k) (q r : Rank a) (h : q.1+1=r.1) (s t : BitSite)
    (he : U.bitSiteOwner S k q r h s=U.bitSiteOwner S k q r h t) :
    amalgamBitRead p q r h s=amalgamBitRead p q r h t := by
  rcases s with ⟨l,b,i,j⟩
  rcases t with ⟨l',c,v,w⟩
  have hh : l=l' := congrArg Prod.fst he
  subst l'
  have hl := congrArg Prod.snd he
  cases l
  · exact PrintedChartSlotDemand.same_bitOwner_same_target S U.leftPair k q r h p.1.1 b c i j v w hl
  · exact PrintedChartSlotDemand.same_bitOwner_same_target S U.rightPair k q r h p.1.2 b c i j v w hl

theorem amalgamBitRead_middle {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (p : U.ActualAmalgam S k) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) :
    amalgamBitRead p q r h (false,true,i,j)=
      amalgamBitRead p q r h
        (true,false,(U.switchWholeTower S k).perm r i,(U.switchWholeTower S k).perm q j) := by
  let F := U.switchWholeTower S k
  let mid := U.leftPair.exactChartDiagram S k true p.1.1
  let mid' := U.rightPair.exactChartDiagram S k false p.1.2
  have hM : F.map mid=mid' := p.2
  have hh := U.leftPair.readBit_movetoImage S k q r h (fun _=>F) (fun _=>mid) true i j
  change occurrenceReadRaw U.leftPair S k (fun _=>F.map mid) (.bit true q r h (F.perm r i) (F.perm q j)) =
    occurrenceReadRaw U.leftPair S k (fun _=>mid) (.bit true q r h i j) at hh
  rw [hM] at hh
  exact hh.symm

/-- Every actual common-middle point yields one coherent bit value
on the quotient of all physical bit occurrences, over every rank. -/
def amalgamGlobalBits {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (p : U.ActualAmalgam S k) : U.GlobalBits S k :=
  fun q r h=>Quot.lift (amalgamBitRead p q r h) (fun s t he=>by
    rcases he with hOwner|⟨i,j,rfl,rfl⟩
    · exact amalgamBitRead_sameOwner p q r h s t hOwner
    · exact amalgamBitRead_middle p q r h i j)

theorem amalgamGlobalBits_reads {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (p : U.ActualAmalgam S k) (q r : Rank a) (h : q.1+1=r.1) (s : BitSite) :
    GlobalBits.atSite (amalgamGlobalBits p) q r h s=amalgamBitRead p q r h s := rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.amalgamGlobalBits_reads

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def replacedEntry (B : U.GlobalBits S k) (l b : Bool) (r : Rank a) (i : ℕ)
    (c : Shape r) (x : c.Entry) : c.Entry :=
  match c with
  | .base _ => x
  | .limit .. => x
  | .successor q h _ => fun j=>GlobalBits.atSite B q.1 r h (l,b,i,j)

def replaceBits (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) : Diagram (printedDiagramSpec S) :=
  fun r i=>replacedEntry B l b r i ((printedDiagramSpec S).shape r) (z b r i)

theorem replaceBits_cast (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r : Rank a) (i : ℕ)
    (c : Shape r) (hc : (printedDiagramSpec S).shape r=c) :
    Eq.mp (congrArg Shape.Entry hc) (replaceBits B l z b r i) =
      replacedEntry B l b r i c (Eq.mp (congrArg Shape.Entry hc) (z b r i)) := by
  subst c
  rfl

theorem replaceBits_base (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r : Rank a) (i : ℕ) (hr : r.1=0) :
    occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.base b r hr i)=
      occurrenceReadRaw (U.endpointPair l) S k z (.base b r hr i) := by
  let h := shape_at_base ((printedDiagramSpec S).shape r) hr
  rw [occurrenceReadRaw_base _ S k _ b r hr i h,occurrenceReadRaw_base _ S k _ b r hr i h,
      replaceBits_cast _ _ _ _ _ _ _ h]
  rfl

theorem replaceBits_path (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r : Rank a) (i : ℕ) (hr : IsSuccLimit r.1) :
    occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.path b r hr i)=
      occurrenceReadRaw (U.endpointPair l) S k z (.path b r hr i) := by
  let h := scheduleShape_limit S r hr
  rw [occurrenceReadRaw_path _ S k _ b r hr i _ _ h,occurrenceReadRaw_path _ S k _ b r hr i _ _ h,
      replaceBits_cast _ _ _ _ _ _ _ h]
  rfl

theorem replaceBits_bit (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (q r : Rank a) (h : q.1+1=r.1)
    (i j : ℕ) :
    occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.bit b q r h i j)=
      GlobalBits.atSite B q r h (l,b,i,j) := by
  obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [occurrenceReadRaw_bit _ S k _ b r ⟨q,hq⟩ h i j p e,replaceBits_cast _ _ _ _ _ _ _ e]
  rfl

theorem replaceBits_compatible (B : U.GlobalBits S k) (l : Bool)
    (z : Bool→Diagram (printedDiagramSpec S))
    (hz : (U.endpointPair l).PhysicalPairCompatible S k z) :
    (U.endpointPair l).PhysicalPairCompatible S k (replaceBits B l z) := by
  intro X Y he
  have hh := hz X Y he
  cases X with
  | base b r h i =>
    cases Y with
    | base c t h' j =>
      rw [replaceBits_base,replaceBits_base]
      exact hh
    | path | bit => cases he
  | path b r h i =>
    cases Y with
    | path c t h' j =>
      rw [replaceBits_path,replaceBits_path]
      exact hh
    | base | bit => cases he
  | bit b q r h i j =>
    cases Y with
    | bit c q' t h' m n =>
      have er : r=t := (PrintedPairOwner.bit.inj he).1
      subst t
      have eq : q=q' := occurrencePredUnique h h'
      subst q'
      have hcast : congrArg PrintedPairOwner.Fibre he = (rfl : Bool=Bool) := Subsingleton.elim _ _
      have he' : U.bitSiteOwner S k q r h (l,b,i,j)=U.bitSiteOwner S k q r h (l,c,m,n) :=
        Prod.ext rfl (PrintedPairOwner.bit.inj he).2
      have hcast' : Eq.mp (congrArg PrintedPairOwner.Fibre he)
          (occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.bit b q r h i j)) =
          occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.bit b q r h i j) :=
        congrArg (fun e : Bool=Bool=>Eq.mp e
          (occurrenceReadRaw (U.endpointPair l) S k (replaceBits B l z) (.bit b q r h i j))) hcast
      refine hcast'.trans ?_
      rw [replaceBits_bit,replaceBits_bit]
      exact GlobalBits.equalOwners B q r h _ _ he'
    | base | path => cases he

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.replaceBits_compatible

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

theorem replaceBits_middle (B : U.GlobalBits S k)
    (x y : Bool→Diagram (printedDiagramSpec S))
    (he : (U.switchWholeTower S k).map (x true)=y false) :
    (U.switchWholeTower S k).map (replaceBits B false x true)=replaceBits B true y false := by
  let F := U.switchWholeTower S k
  funext r i
  let j := (F.perm r).symm i
  have ej : (F.perm r) j=i := (F.perm r).apply_symm_apply i
  rw [←ej]
  let D := printedDiagramSpec S
  have hC (c : Shape r) (hc : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry hc) (F.map (replaceBits B false x true) r (F.perm r j)) =
      Eq.mp (congrArg Shape.Entry hc) (replaceBits B true y false r (F.perm r j)) := by
    have hp : Eq.mp (congrArg Shape.Entry hc) (F.map (x true) r (F.perm r j)) =
        Eq.mp (congrArg Shape.Entry hc) (y false r (F.perm r j)) :=
      congrArg (fun z : Diagram D=>Eq.mp (congrArg Shape.Entry hc) (z r (F.perm r j))) he
    rw [F.cast_map_entry r c hc] at hp
    rw [F.cast_map_entry r c hc,replaceBits_cast _ _ _ _ _ _ _ hc,
      replaceBits_cast _ _ _ _ _ _ _ hc]
    cases c with
    | base | limit => exact hp
    | successor q eq p =>
      funext n
      let j' := (F.perm q.1).symm n
      change GlobalBits.atSite B q.1 r eq (false,true,j,j') =
        GlobalBits.atSite B q.1 r eq (true,false,F.perm r j,n)
      rw [GlobalBits.middleSwitch B q.1 r eq j j']
      exact congrArg (fun m=>GlobalBits.atSite B q.1 r eq (true,false,F.perm r j,m))
        ((F.perm q.1).apply_symm_apply n)
  exact hC _ rfl

/-- Arbitrary independent assignments on the physical bit quotient
can be installed simultaneously across all ranks of an actual
common-middle point, while leaving both charts' payloads and paths fixed. -/
def amalgamWithBits (p : U.ActualAmalgam S k) (B : U.GlobalBits S k) : U.ActualAmalgam S k := by
  let x := fun b=>U.leftPair.exactChartDiagram S k b p.1.1
  let y := fun b=>U.rightPair.exactChartDiagram S k b p.1.2
  let x' := replaceBits B false x
  let y' := replaceBits B true y
  have hx : U.leftPair.PhysicalPairCompatible S k x' :=
    replaceBits_compatible B false x (U.leftPair.rawPairCompatible_of_chart S k p.1.1)
  have hy : U.rightPair.PhysicalPairCompatible S k y' :=
    replaceBits_compatible B true y (U.rightPair.rawPairCompatible_of_chart S k p.1.2)
  let cl := U.leftPair.chartFromCompatible S k x'
  let cr := U.rightPair.chartFromCompatible S k y'
  refine ⟨(cl,cr),?_⟩
  change (U.switchWholeTower S k).map (U.leftPair.exactChartDiagram S k true cl)=
    U.rightPair.exactChartDiagram S k false cr
  rw [U.leftPair.chartFromCompatible_reads S k x' hx,U.rightPair.chartFromCompatible_reads S k y' hy]
  exact replaceBits_middle B x y p.2

theorem amalgamWithBits_left (p : U.ActualAmalgam S k) (B : U.GlobalBits S k) (b : Bool) :
    U.leftPair.exactChartDiagram S k b (amalgamWithBits p B).1.1 =
      replaceBits B false (fun b=>U.leftPair.exactChartDiagram S k b p.1.1) b :=
  U.leftPair.chartFromCompatible_reads S k _ (replaceBits_compatible B false _
    (U.leftPair.rawPairCompatible_of_chart S k p.1.1)) b

theorem amalgamWithBits_right (p : U.ActualAmalgam S k) (B : U.GlobalBits S k) (b : Bool) :
    U.rightPair.exactChartDiagram S k b (amalgamWithBits p B).1.2 =
      replaceBits B true (fun b=>U.rightPair.exactChartDiagram S k b p.1.2) b :=
  U.rightPair.chartFromCompatible_reads S k _ (replaceBits_compatible B true _
    (U.rightPair.rawPairCompatible_of_chart S k p.1.2)) b

theorem amalgamWithBits_reads (p : U.ActualAmalgam S k) (B : U.GlobalBits S k) :
    amalgamGlobalBits (amalgamWithBits p B)=B := by
  funext q r h t
  refine Quot.inductionOn t ?_
  rintro ⟨l,b,i,j⟩
  change amalgamBitRead (amalgamWithBits p B) q r h (l,b,i,j)=B.atSite q r h (l,b,i,j)
  cases l
  · have e : (fun b=>U.leftPair.exactChartDiagram S k b (amalgamWithBits p B).1.1) =
        replaceBits B false (fun b=>U.leftPair.exactChartDiagram S k b p.1.1) :=
      funext (amalgamWithBits_left p B)
    change occurrenceReadRaw U.leftPair S k
      (fun b=>U.leftPair.exactChartDiagram S k b (amalgamWithBits p B).1.1) (.bit b q r h i j)=_
    rw [e]
    exact replaceBits_bit B false _ b q r h i j
  · have e : (fun b=>U.rightPair.exactChartDiagram S k b (amalgamWithBits p B).1.2) =
        replaceBits B true (fun b=>U.rightPair.exactChartDiagram S k b p.1.2) :=
      funext (amalgamWithBits_right p B)
    change occurrenceReadRaw U.rightPair S k
      (fun b=>U.rightPair.exactChartDiagram S k b (amalgamWithBits p B).1.2) (.bit b q r h i j)=_
    rw [e]
    exact replaceBits_bit B true _ b q r h i j

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.amalgamWithBits_reads

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

inductive PhysicalTower
  | left | middle | right
  deriving DecidableEq

def independentPhysicalBit (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q r : Rank a) :
    BitSite→PhysicalTower×ℕ×ℕ
  | (false,false,i,j) => (.left,i,j)
  | (false,true,i,j) => (.middle,i,j)
  | (true,false,i,j) => (.middle,(U.switchWholeTower S k).perm r |>.symm i,
      (U.switchWholeTower S k).perm q |>.symm j)
  | (true,true,i,j) => (.right,i,j)

def independentPhysicalSite : PhysicalTower×ℕ×ℕ→BitSite
  | (.left,i,j) => (false,false,i,j)
  | (.middle,i,j) => (false,true,i,j)
  | (.right,i,j) => (true,true,i,j)

theorem bitSiteOwner_noExceptional (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hq : k.1<q.1) (hr : r.1≠k.1+2)
    (l b : Bool) (i j : ℕ) :
    U.bitSiteOwner S k q r h (l,b,i,j)=(l,.ordinary (.side b i) (.side b j)) := by
  have hq' : q.1<r.1 := (lt_add_one _).trans_eq h
  have hr' : k.1<r.1 := hq.trans hq'
  have hFirst : r.1≠k.1+1 := fun e=>hq.ne (congrArg Subtype.val (occurrencePredUnique h e.symm)).symm
  have hqNe : q≠k := fun e=>hq.ne (congrArg Subtype.val e).symm
  have hrNe : r≠k := fun e=>hr'.ne (congrArg Subtype.val e).symm
  simp [bitSiteOwner,printedPairEdgeMode,hFirst,hr,PairWindowSpec.bitOwner,PairWindowSpec.vertexOwner,
    not_lt_of_ge hq.le,hqNe,not_lt_of_ge hr'.le,hrNe]

/-- Above the exceptional window the physical bit quotient has
exactly three independent tower banks, even on addressed ranks
where the middle's raw indices may still have to be transported. -/
def independentPhysicalBitEquiv (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hq : k.1<q.1) (hr : r.1≠k.1+2) :
    U.BitQuotient S k q r h ≃ (PhysicalTower×ℕ×ℕ) where
  toFun := Quot.lift (U.independentPhysicalBit S k q r) (fun s t he=>by
    rcases he with hOwner|⟨i,j,rfl,rfl⟩
    · rcases s with ⟨l,b,i,j⟩
      rcases t with ⟨l',c,m,n⟩
      rw [U.bitSiteOwner_noExceptional S k q r h hq hr,U.bitSiteOwner_noExceptional S k q r h hq hr] at hOwner
      have hl : l=l' := congrArg Prod.fst hOwner
      have hCols := PrintedPairBitOwner.ordinary.inj (congrArg Prod.snd hOwner)
      obtain ⟨hb,hi⟩ := PrintedVertexOwner.side.inj hCols.1
      have hj := (PrintedVertexOwner.side.inj hCols.2).2
      subst l' c m n
      rfl
    · simp [independentPhysicalBit])
  invFun := fun v=>Quot.mk _ (independentPhysicalSite v)
  left_inv := by
    intro s
    refine Quot.inductionOn s ?_
    rintro ⟨l,b,i,j⟩
    cases l <;> cases b <;> try rfl
    change Quot.mk (U.bitSiteStep S k q r h)
        (false,true,(U.switchWholeTower S k).perm r |>.symm i,
          (U.switchWholeTower S k).perm q |>.symm j) =
      Quot.mk (U.bitSiteStep S k q r h) (true,false,i,j)
    exact Quot.sound (Or.inr ⟨((U.switchWholeTower S k).perm r).symm i,
      ((U.switchWholeTower S k).perm q).symm j,rfl,by simp⟩)
  right_inv := by
    rintro ⟨c,i,j⟩
    cases c <;> rfl

theorem bitSiteOwner_belowSplit (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hr : r.1<k.1) (l b : Bool) (i j : ℕ) :
    U.bitSiteOwner S k q r h (l,b,i,j)=(l,.ordinary (.prefix i) (.prefix j)) := by
  have hq : q.1<k.1 := ((lt_add_one _).trans_eq h).trans hr
  simp [bitSiteOwner,printedPairEdgeMode_beforeSplit hr.le,PairWindowSpec.bitOwner,PairWindowSpec.vertexOwner,hr,hq]

/-- Below the split the three banks have literally one common
bit value per raw incoming/outgoing slot pair. -/
def commonPhysicalBitEquiv (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hr : r.1<k.1) :
    U.BitQuotient S k q r h ≃ (ℕ×ℕ) where
  toFun := Quot.lift (fun s : BitSite=>s.2.2) (fun s t he=>by
    rcases he with hOwner|⟨i,j,rfl,rfl⟩
    · rcases s with ⟨l,b,i,j⟩
      rcases t with ⟨l',c,m,n⟩
      rw [U.bitSiteOwner_belowSplit S k q r h hr,U.bitSiteOwner_belowSplit S k q r h hr] at hOwner
      obtain ⟨hi,hj⟩ := PrintedPairBitOwner.ordinary.inj (congrArg Prod.snd hOwner)
      exact Prod.ext (PrintedVertexOwner.prefix.inj hi) (PrintedVertexOwner.prefix.inj hj)
    · have hq : q.1<k.1 := ((lt_add_one _).trans_eq h).trans hr
      simp [U.switchWholeTower_perm_belowSplit S k r hr,U.switchWholeTower_perm_belowSplit S k q hq])
  invFun := fun v=>Quot.mk _ (false,false,v.1,v.2)
  left_inv := by
    intro s
    refine Quot.inductionOn s ?_
    rintro ⟨l,b,i,j⟩
    change Quot.mk (U.bitSiteStep S k q r h) (false,false,i,j)=
      Quot.mk (U.bitSiteStep S k q r h) (l,b,i,j)
    have same (e b c : Bool) : Quot.mk (U.bitSiteStep S k q r h) (e,b,i,j)=
        Quot.mk (U.bitSiteStep S k q r h) (e,c,i,j) := by
      apply Quot.sound
      left
      rw [U.bitSiteOwner_belowSplit S k q r h hr,U.bitSiteOwner_belowSplit S k q r h hr]
    cases l
    · exact same false false b
    · have hq : q.1<k.1 := ((lt_add_one _).trans_eq h).trans hr
      refine (same false false true).trans (Eq.trans ?_ (same true false b))
      apply Quot.sound
      right
      exact ⟨i,j,rfl,by simp [U.switchWholeTower_perm_belowSplit S k r hr,
        U.switchWholeTower_perm_belowSplit S k q hq]⟩
  right_inv := by rintro ⟨i,j⟩;rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.independentPhysicalBitEquiv
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.commonPhysicalBitEquiv

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem CommonMiddleWindow.switchWholeTower_slot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (i : ℕ) :
    (scheduleNode S r).slot ((U.switchWholeTower S k).perm r i) =
      U.switchRawDigit k r ((scheduleNode S r).slot i) := by
  change (scheduleNode S r).slot
    (freeWarpIndex (S:=S) (U.switchChild (L:=L) k) (U.switchRawDigit k) r i) = _
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := h
    rw [freeWarpIndex_occurrence _ _ o]
    rcases o with ⟨s,hs,n,hn⟩
    have er : (scheduleLadder L s hs n).1=r := Subtype.ext hn
    subst r
    have hSw : U.switchChild (L:=L) k s = (fun m (_ : Word m)=>U.switchRawDigit k (scheduleLadder L s hs m).1) := by
      funext m w
      simp [CommonMiddleWindow.switchChild,hs]
    cases n
    · rw [scheduleNode_limitZero S s hs]
      simp only [NodeChart.slot,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [hSw,wordWarp_levelwise]
      simp [CommonMiddleWindow.switchChild,hs]
    · rename_i n
      obtain ⟨hL,hn⟩ := scheduleNode_limitLater S s hs n
      rw [hn]
      simp only [NodeChart.slot,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [hSw,wordWarp_levelwise]
      simp [CommonMiddleWindow.switchChild,hs]
  · rw [freeWarpIndex,dite_eq_right h]
    have hr : scheduleNode S r=.plain := by simp [scheduleNode,h]
    rw [hr]
    rfl

theorem CommonMiddleWindow.switchWholeTower_childDigit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (i : ℕ) :
    (actualPairRankPosition S U.rightPair k r false ((U.switchWholeTower S k).perm r i)).2 =
      U.switchDigit k r (actualPairRankPosition S U.leftPair k r true i).2 := by
  unfold actualPairRankPosition
  rw [NodeChart.pairPosition_slot,NodeChart.pairPosition_slot,U.switchWholeTower_slot S k r i]
  unfold switchRawDigit
  simp

theorem CommonMiddleWindow.switchWholeTower_actualParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (hr : r.1≤k.1+2) (i : ℕ) :
    (actualPairRankPosition S U.rightPair k r false ((U.switchWholeTower S k).perm r i)).1 =
      (actualPairRankPosition S U.leftPair k r true i).1 := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    unfold actualPairRankPosition
    generalize hN : scheduleNode S r=N at hp ⊢
    cases N with
    | plain | first => rfl
    | later => simp [NodeChart.parent] at hp
  | some p =>
    have hP : parentSpec ((printedDiagramSpec S).shape r)=some p :=
      ((printedDiagramAddressData S).nodeParent r).trans hp
    have hk := printedParent_below_window S gap k r hr p hp
    apply (scheduleNode S r).physicalParentCode.injective
    rw [actualPairRankPosition_parent S U.rightPair k r false p hP,
        actualPairRankPosition_parent S U.leftPair k r true p hP]
    exact U.switchWholeTower_parent_fixed S k r p hP hk i


theorem middleSwitch_two_casts {A A' B B' X : Type v} (al : A=B) (ar : A'=B')
    (L : X≃B) (R : X≃B') (d : A) :
    ((Equiv.cast ar).trans R.symm)
        (((Equiv.cast al).trans (L.symm.trans (R.trans (Equiv.cast ar.symm)))) d)=
      ((Equiv.cast al).trans L.symm) d := by
  subst A A'
  simp

theorem CommonMiddleWindow.middleSplitDigit_switch {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k : Rank a) (d : (U.leftPair.childAt k k true).Digit) :
    U.middleSplitDigit k true (U.switchDigit k k d)=U.middleSplitDigit k false d := by
  unfold middleSplitDigit switchDigit
  rw [dite_eq_left rfl]
  exact middleSwitch_two_casts _ _ middleLeftSplitView middleRightSplitView d

theorem CommonMiddleWindow.middleSuccessorDigit_switch {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k r : Rank a) (h : r.1=k.1+1)
    (d : (U.leftPair.childAt k r true).Digit) :
    U.middleSuccessorDigit k r h true (U.switchDigit k r d)=U.middleSuccessorDigit k r h false d := by
  have hn : r.1≠k.1 := (h.symm ▸ lt_add_one k.1).ne'
  unfold middleSuccessorDigit switchDigit
  rw [dite_eq_right hn,dite_eq_left h]
  exact middleSwitch_two_casts _ _ U.leftMemberView U.rightMemberView d

theorem CommonMiddleWindow.middleSplitPosition_switch {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (i : ℕ) :
    U.middleSplitPosition S k true ((U.switchWholeTower S k).perm k i)=
      U.middleSplitPosition S k false i := by
  apply Prod.ext
  · exact U.switchWholeTower_actualParent S gap k k
      (by rw [←one_add_one_eq_two,←add_assoc]; exact ((lt_add_one _).trans (lt_add_one _)).le) i
  · change U.middleSplitDigit k true
      (actualPairRankPosition S U.rightPair k k false ((U.switchWholeTower S k).perm k i)).2=
      U.middleSplitDigit k false (actualPairRankPosition S U.leftPair k k true i).2
    rw [U.switchWholeTower_childDigit S k k i]
    exact U.middleSplitDigit_switch k _

theorem CommonMiddleWindow.middleSuccessorPosition_switch {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    U.middleSuccessorPosition S k r h true ((U.switchWholeTower S k).perm r i)=
      U.middleSuccessorPosition S k r h false i := by
  apply Prod.ext
  · exact U.switchWholeTower_actualParent S gap k r (windowFirst_le_second k r h) i
  · change U.middleSuccessorDigit k r h true
      (actualPairRankPosition S U.rightPair k r false ((U.switchWholeTower S k).perm r i)).2=
      U.middleSuccessorDigit k r h false (actualPairRankPosition S U.leftPair k r true i).2
    rw [U.switchWholeTower_childDigit S k r i]
    exact U.middleSuccessorDigit_switch k r h _

theorem CommonMiddleWindow.actualMiddleFirstOwner_switch {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (h : r.1=k.1+1) (i j : ℕ) :
    U.actualMiddleFirstOwner S k r h true ((U.switchWholeTower S k).perm r i)
      ((U.switchWholeTower S k).perm k j)=U.actualMiddleFirstOwner S k r h false i j := by
  unfold actualMiddleFirstOwner
  rw [U.middleSplitPosition_switch S gap k j,U.middleSuccessorPosition_switch S gap k r h i]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.switchWholeTower_childDigit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.switchWholeTower_actualParent

#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualMiddleFirstOwner_switch

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}


theorem splitCast_true_value {D : Type} {b : Bool} (hD : D=SplitChildDigit b)
    (hb : b=true) (x : D) :
    (Equiv.cast (hD.trans (congrArg SplitChildDigit hb)) x).1=(Equiv.cast hD x).1 := by
  subst b
  rfl

theorem middleSplitPosition_left_of_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (j n : ℕ) (h : (U.leftPair.splitDigitRaw S k true j).1=.inl n) :
    (U.middleSplitPosition S k false j).2=.inl n := by
  apply (middleLeftSplitView_isCommon _ n).mp
  have he : (U.leftPair.childAt k k true).Digit=SplitChildDigit true := by
    simp [PairWindowSpec.childAt,PairChildSpec.Digit,U.leftMiddlePrivate]
  let x := (actualPairRankPosition S U.leftPair k k true j).2
  have hcast : (Equiv.cast he x).1=.inl n := by
    let hp : (U.leftPair.childAt k k true).Digit=SplitChildDigit (U.leftPair.privatePart true) :=
      congrArg PairChildSpec.Digit (show U.leftPair.childAt k k true=.split (U.leftPair.privatePart true) by simp [PairWindowSpec.childAt])
    exact (splitCast_true_value hp U.leftMiddlePrivate x).trans h
  change (middleLeftSplitView (middleLeftSplitView.symm (Equiv.cast he x))).1=.inl n
  rw [Equiv.apply_symm_apply]
  exact hcast

theorem middleSplitPosition_right_of_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (j n : ℕ) (h : (U.rightPair.splitDigitRaw S k false j).1=.inl n) :
    (U.middleSplitPosition S k true j).2=.inr (.inl n) := by
  apply (middleRightSplitView_isCommon _ n).mp
  have he : (U.rightPair.childAt k k false).Digit=SplitChildDigit true := by
    simp [PairWindowSpec.childAt,PairChildSpec.Digit,U.rightMiddlePrivate]
  let x := (actualPairRankPosition S U.rightPair k k false j).2
  have hcast : (Equiv.cast he x).1=.inl n := by
    let hp : (U.rightPair.childAt k k false).Digit=SplitChildDigit (U.rightPair.privatePart false) :=
      congrArg PairChildSpec.Digit (show U.rightPair.childAt k k false=.split (U.rightPair.privatePart false) by simp [PairWindowSpec.childAt])
    exact (splitCast_true_value hp U.rightMiddlePrivate x).trans h
  change (middleRightSplitView (middleRightSplitView.symm (Equiv.cast he x))).1=.inl n
  rw [Equiv.apply_symm_apply]
  exact hcast

theorem endpointSplitPosition_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (j : ℕ) :
    (U.endpointSplitPosition S k s j).2=(U.endpointPair s).splitDigitRaw S k s j := by
  cases s <;> rfl

theorem endpointSuccessorPosition_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (s : Bool) (i : ℕ) :
    (U.endpointSuccessorPosition S k r h s i).2=(U.endpointPair s).classDigitRaw S k r h s i := by
  cases s <;> rfl

theorem middleSuccessorPosition_left_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    U.leftMemberView ((U.middleSuccessorPosition S k r h false i).2)=U.leftPair.classDigitRaw S k r h true i := by
  change U.leftMemberView (U.leftMemberView.symm (U.leftPair.classDigitRaw S k r h true i))=_
  rw [Equiv.apply_symm_apply]

theorem middleSuccessorPosition_right_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    U.rightMemberView ((U.middleSuccessorPosition S k r h true i).2)=U.rightPair.classDigitRaw S k r h false i := by
  change U.rightMemberView (U.rightMemberView.symm (U.rightPair.classDigitRaw S k r h false i))=_
  rw [Equiv.apply_symm_apply]


def pairKindInMiddle (l : Bool) : SplitClassKind→PrintedJunctionClassKind
  | .twoSided => .twoSided
  | .leftOnly => if l then .middleOnly else .endpointOnly
  | .rightOnly => if l then .endpointOnly else .middleOnly

theorem pairKindInMiddle_endpoint (l : Bool) (k : SplitClassKind) (h : k.incident l=true) :
    PrintedJunctionClassKind.endpoint (decide (k=.twoSided))=pairKindInMiddle l k := by
  cases l <;> cases k <;> simp_all [SplitClassKind.incident,pairKindInMiddle,PrintedJunctionClassKind.endpoint]

theorem pairKindInMiddle_middle (l : Bool) (k : SplitClassKind) (h : k.incident (!l)=true) :
    PrintedJunctionClassKind.middle (decide (k=.twoSided))=pairKindInMiddle l k := by
  cases l <;> cases k <;> simp_all [SplitClassKind.incident,pairKindInMiddle,PrintedJunctionClassKind.middle]

def commonFirstPhysical (l : Bool) (c : PrintedFirstClassKey) (p n : ℕ) : PrintedThreeTowerBit :=
  .common l c.1 (pairKindInMiddle l c.2.1) c.2.2 (Nat.pair p n)

theorem actualEndpointFirstOwner_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l : Bool) (i j n : ℕ)
    (hs : ((U.endpointPair l).splitDigitRaw S k l j).1=.inl n) :
    U.actualEndpointFirstOwner S k r h l i j =
      commonFirstPhysical l ((U.endpointPair l).firstClassKey S k r h l i)
        (pairRawParentKey (U.endpointPair l) S k k l j) n := by
  let P := U.endpointPair l
  let R := P.classDigitRaw S k r h l i
  dsimp only [actualEndpointFirstOwner,PrintedThreeTowerBit.lowerEndpoint]
  rw [U.endpointSplitPosition_raw S k l j,hs]
  simp only [endpointGlobalSplit,Sum.map_inl]
  simp only [endpointBitRow,endpointClassOn,U.endpointSuccessorPosition_raw S k r h l i,
    middleIncidentCode,commonFirstPhysical,PairWindowSpec.firstClassKey,firstSuccessorClassOwner,
    pairRawParentKey]
  rw [pairKindInMiddle_endpoint l _ R.1.2.2]
  rfl

theorem actualLeftMiddleFirstOwner_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (i j n : ℕ)
    (hs : (U.leftPair.splitDigitRaw S k true j).1=.inl n) :
    U.actualMiddleFirstOwner S k r h false i j =
      commonFirstPhysical false (U.leftPair.firstClassKey S k r h true i)
        (pairRawParentKey U.leftPair S k k true j) n := by
  let R := U.leftPair.classDigitRaw S k r h true i
  let a' := U.middleSuccessorPosition S k r h false i
  have hc := (U.leftMemberView_class a'.2).symm.trans
    (congrArg firstSuccessorClassOwner (U.middleSuccessorPosition_left_raw S k r h i))
  have hInc : U.incidentCode false a'.2.1=(decide (R.1.1=.twoSided),R.2.1) := by
    exact congrArg (fun v : SplitClassKind×ℕ=>(decide (v.1=.twoSided),v.2)) hc
  dsimp only [actualMiddleFirstOwner]
  rw [U.middleSplitPosition_left_of_common S k j n hs]
  change PrintedThreeTowerBit.lowerMiddle (U.bitRow ((scheduleNode S r).physicalParentCode a'.1) a'.2)
    (.inl (false,Nat.pair (pairRawParentKey U.leftPair S k k true j) n))=_
  simp only [PrintedThreeTowerBit.lowerMiddle,bitRow_classOn]
  change PrintedThreeTowerBit.common false ((scheduleNode S r).physicalParentCode a'.1)
    (.middle (U.incidentCode false a'.2.1).1) (U.incidentCode false a'.2.1).2
    (Nat.pair (pairRawParentKey U.leftPair S k k true j) n)=_
  rw [hInc,pairKindInMiddle_middle false _ R.1.2.2]
  rfl

theorem actualRightMiddleFirstOwner_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (i j n : ℕ)
    (hs : (U.rightPair.splitDigitRaw S k false j).1=.inl n) :
    U.actualMiddleFirstOwner S k r h true i j =
      commonFirstPhysical true (U.rightPair.firstClassKey S k r h false i)
        (pairRawParentKey U.rightPair S k k false j) n := by
  let R := U.rightPair.classDigitRaw S k r h false i
  let a' := U.middleSuccessorPosition S k r h true i
  have hc := (U.rightMemberView_class a'.2).symm.trans
    (congrArg firstSuccessorClassOwner (U.middleSuccessorPosition_right_raw S k r h i))
  have hInc : U.incidentCode true a'.2.2.1=(decide (R.1.1=.twoSided),R.2.1) := by
    exact congrArg (fun v : SplitClassKind×ℕ=>(decide (v.1=.twoSided),v.2)) hc
  dsimp only [actualMiddleFirstOwner]
  rw [U.middleSplitPosition_right_of_common S k j n hs]
  change PrintedThreeTowerBit.lowerMiddle (U.bitRow ((scheduleNode S r).physicalParentCode a'.1) a'.2)
    (.inl (true,Nat.pair (pairRawParentKey U.rightPair S k k false j) n))=_
  simp only [PrintedThreeTowerBit.lowerMiddle,bitRow_classOn]
  change PrintedThreeTowerBit.common true ((scheduleNode S r).physicalParentCode a'.1)
    (.middle (U.incidentCode true a'.2.2.1).1) (U.incidentCode true a'.2.2.1).2
    (Nat.pair (pairRawParentKey U.rightPair S k k false j) n)=_
  rw [hInc,pairKindInMiddle_middle true _ R.1.2.2]
  rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualEndpointFirstOwner_common
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualLeftMiddleFirstOwner_common
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualRightMiddleFirstOwner_common

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def firstPhysicalBitName (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) : BitSite→PrintedThreeTowerBit
  | (false,false,i,j) => U.actualEndpointFirstOwner S k r h false i j
  | (false,true,i,j) => U.actualMiddleFirstOwner S k r h false i j
  | (true,false,i,j) => U.actualMiddleFirstOwner S k r h true i j
  | (true,true,i,j) => U.actualEndpointFirstOwner S k r h true i j

theorem firstPhysicalBitName_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l b : Bool) (i j n : ℕ)
    (hs : ((U.endpointPair l).splitDigitRaw S k b j).1=.inl n) :
    U.firstPhysicalBitName S k r h (l,b,i,j) =
      commonFirstPhysical l ((U.endpointPair l).firstClassKey S k r h b i)
        (pairRawParentKey (U.endpointPair l) S k k b j) n := by
  cases l <;> cases b
  · exact U.actualEndpointFirstOwner_common S k r h false i j n hs
  · exact U.actualLeftMiddleFirstOwner_common S k r h i j n hs
  · exact U.actualRightMiddleFirstOwner_common S k r h i j n hs
  · exact U.actualEndpointFirstOwner_common S k r h true i j n hs

theorem firstPhysicalBitName_respectsLocalOwners (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l b c : Bool) (i j m n : ℕ)
    (e : (U.endpointPair l).bitOwner S k k r (printedPairEdgeMode k k r h.symm) b i j =
      (U.endpointPair l).bitOwner S k k r (printedPairEdgeMode k k r h.symm) c m n) :
    U.firstPhysicalBitName S k r h (l,b,i,j)=U.firstPhysicalBitName S k r h (l,c,m,n) := by
  let P := U.endpointPair l
  have hgt : k.1<r.1 := (lt_add_one _).trans_eq h.symm
  have hne : r≠k := fun e=>(ne_of_gt hgt) (congrArg Subtype.val e)
  have hup (s : Bool) (i : ℕ) : P.vertexOwner S k r s i=.side s i := by
    simp [PairWindowSpec.vertexOwner,not_lt_of_ge hgt.le,hne]
  have hCommon (s : Bool) (j w : ℕ) (hw : (P.splitDigitRaw S k s j).1=.inl w) :
      P.vertexOwner S k k s j=.sharedSplit (pairRawParentKey P S k k s j) w := by
    simp [PairWindowSpec.vertexOwner,hw,pairRawParentKey]
  have hPrivate (s : Bool) (j w : ℕ) (hw : (P.splitDigitRaw S k s j).1=.inr w) :
      P.vertexOwner S k k s j=.side s j := by simp [PairWindowSpec.vertexOwner,hw]
  change P.bitOwner S k k r (printedPairEdgeMode k k r h.symm) b i j =
    P.bitOwner S k k r (printedPairEdgeMode k k r h.symm) c m n at e
  unfold printedPairEdgeMode at e
  rw [dite_eq_left h] at e
  cases hj : (P.splitDigitRaw S k b j).1 with
  | inl u =>
    have hJ : P.splitCommonRaw S k b j := ⟨u,hj⟩
    cases hn : (P.splitDigitRaw S k c n).1 with
    | inl v =>
      have hN : P.splitCommonRaw S k c n := ⟨v,hn⟩
      simp only [PairWindowSpec.bitOwner,ite_eq_left hJ,ite_eq_left hN,hCommon b j u hj,
        hCommon c n v hn] at e
      obtain ⟨ek,ev⟩ := PrintedPairBitOwner.classCommon.inj e
      obtain ⟨ep,ew⟩ := PrintedVertexOwner.sharedSplit.inj ev
      rw [U.firstPhysicalBitName_common S k r h l b i j u hj,
        U.firstPhysicalBitName_common S k r h l c m n v hn,ek,ep,ew]
    | inr v =>
      have hN : ¬P.splitCommonRaw S k c n := by simp [PairWindowSpec.splitCommonRaw,hn]
      simp only [PairWindowSpec.bitOwner,ite_eq_left hJ,ite_eq_right hN,reduceCtorEq] at e
  | inr u =>
    have hJ : ¬P.splitCommonRaw S k b j := by simp [PairWindowSpec.splitCommonRaw,hj]
    cases hn : (P.splitDigitRaw S k c n).1 with
    | inl v =>
      have hN : P.splitCommonRaw S k c n := ⟨v,hn⟩
      simp only [PairWindowSpec.bitOwner,ite_eq_right hJ,ite_eq_left hN,reduceCtorEq] at e
    | inr v =>
      have hN : ¬P.splitCommonRaw S k c n := by simp [PairWindowSpec.splitCommonRaw,hn]
      simp only [PairWindowSpec.bitOwner,ite_eq_right hJ,ite_eq_right hN,hup,
        hPrivate b j u hj,hPrivate c n v hn] at e
      obtain ⟨eu,el⟩ := PrintedPairBitOwner.ordinary.inj e
      obtain ⟨eb,ei⟩ := PrintedVertexOwner.side.inj eu
      have ej := (PrintedVertexOwner.side.inj el).2
      subst c m n
      rfl

/-- The actual first-successor finite window has exactly the physical
owner readings used in the generic split and new member trials, in
the sense needed for distinctness: this named owner factors through
the actual bit quotient (no finer hidden identification is assumed). -/
def firstPhysicalNameOnQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (h : r.1=k.1+1) :
    U.BitQuotient S k k r h.symm→PrintedThreeTowerBit :=
  Quot.lift (U.firstPhysicalBitName S k r h) (fun s t he=>by
    rcases he with hOwner|⟨i,j,rfl,rfl⟩
    · rcases s with ⟨l,b,i,j⟩
      rcases t with ⟨l',c,m,n⟩
      have hh : l=l' := congrArg Prod.fst hOwner
      subst l'
      exact U.firstPhysicalBitName_respectsLocalOwners S k r h l b c i j m n (congrArg Prod.snd hOwner)
    · exact (U.actualMiddleFirstOwner_switch S gap k r h i j).symm)

theorem firstPhysicalNameOnQuotient_reads (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (h : r.1=k.1+1) (s : BitSite) :
    U.firstPhysicalNameOnQuotient S gap k r h (Quot.mk _ s)=U.firstPhysicalBitName S k r h s := rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.firstPhysicalNameOnQuotient

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def endpointSplitName (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (j : ℕ) : PrintedSplitDatum :=
  let x := U.endpointSplitPosition S k l j
  let p := (scheduleNode S k).physicalParentCode x.1
  match x.2.1 with
  | .inl n => .common l p n
  | .inr n => .endpointPrivate l p n

def middleSplitName (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (j : ℕ) : PrintedSplitDatum :=
  let x := U.middleSplitPosition S k l j
  let p := (scheduleNode S k).physicalParentCode x.1
  match x.2 with
  | .inl n => .common false p n
  | .inr (.inl n) => .common true p n
  | .inr (.inr n) => .middleD p n

def splitPhysicalName (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) : Bool×Bool×ℕ→PrintedSplitDatum
  | (false,false,j) => U.endpointSplitName S k false j
  | (false,true,j) => U.middleSplitName S k false j
  | (true,false,j) => U.middleSplitName S k true j
  | (true,true,j) => U.endpointSplitName S k true j

theorem splitPhysicalName_common (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l b : Bool) (j n : ℕ)
    (h : ((U.endpointPair l).splitDigitRaw S k b j).1=.inl n) :
    U.splitPhysicalName S k (l,b,j)=.common l (pairRawParentKey (U.endpointPair l) S k k b j) n := by
  cases l <;> cases b
  · change U.endpointSplitName S k false j=_
    dsimp only [endpointSplitName]
    rw [U.endpointSplitPosition_raw S k false j,h]
    rfl
  · change U.middleSplitName S k false j=_
    dsimp only [middleSplitName]
    rw [U.middleSplitPosition_left_of_common S k j n h]
    rfl
  · change U.middleSplitName S k true j=_
    dsimp only [middleSplitName]
    rw [U.middleSplitPosition_right_of_common S k j n h]
    rfl
  · change U.endpointSplitName S k true j=_
    dsimp only [endpointSplitName]
    rw [U.endpointSplitPosition_raw S k true j,h]
    rfl

theorem splitPhysicalName_respectsLocalOwners (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l b c : Bool) (j n : ℕ)
    (e : (U.endpointPair l).vertexOwner S k k b j = (U.endpointPair l).vertexOwner S k k c n) :
    U.splitPhysicalName S k (l,b,j)=U.splitPhysicalName S k (l,c,n) := by
  let P := U.endpointPair l
  change P.vertexOwner S k k b j=P.vertexOwner S k k c n at e
  cases hj : (P.splitDigitRaw S k b j).1 with
  | inl u =>
    cases hn : (P.splitDigitRaw S k c n).1 with
    | inl v =>
      unfold PairWindowSpec.vertexOwner at e
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl,hj,hn] at e
      obtain ⟨ep,ev⟩ := PrintedVertexOwner.sharedSplit.inj e
      rw [U.splitPhysicalName_common S k l b j u hj,
        U.splitPhysicalName_common S k l c n v hn]
      exact congrArg₂ (PrintedSplitDatum.common l) ep ev
    | inr v =>
      simp [PairWindowSpec.vertexOwner,hj,hn] at e
  | inr u =>
    cases hn : (P.splitDigitRaw S k c n).1 with
    | inl v =>
      simp [PairWindowSpec.vertexOwner,hj,hn] at e
    | inr v =>
      unfold PairWindowSpec.vertexOwner at e
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl,hj,hn] at e
      obtain ⟨eb,ej⟩ := PrintedVertexOwner.side.inj e
      subst c n
      rfl

theorem splitPhysicalName_middleSwitch (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (j : ℕ) :
    U.splitPhysicalName S k (false,true,j)=
      U.splitPhysicalName S k (true,false,(U.switchWholeTower S k).perm k j) := by
  change U.middleSplitName S k false j=
    U.middleSplitName S k true ((U.switchWholeTower S k).perm k j)
  dsimp only [middleSplitName]
  rw [U.middleSplitPosition_switch S gap k j]

theorem incomingPhysicalName_compatible (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q : Rank a) (h : q.1+1=k.1) (s t : BitSite)
    (e : U.bitSiteStep S k q k h s t) :
    PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k (s.1,s.2.1,s.2.2.1)) s.2.2.2 =
      .incoming (U.splitPhysicalName S k (t.1,t.2.1,t.2.2.1)) t.2.2.2 := by
  have hq : q.1<k.1 := (lt_add_one _).trans_eq h
  rcases e with he|⟨i,j,rfl,rfl⟩
  · rcases s with ⟨l,b,i,j⟩
    rcases t with ⟨l',c,m,n⟩
    have hl : l=l' := congrArg Prod.fst he
    subst l'
    have hh := congrArg Prod.snd he
    change (U.endpointPair l).bitOwner S k q k (printedPairEdgeMode k q k h) b i j=
      (U.endpointPair l).bitOwner S k q k (printedPairEdgeMode k q k h) c m n at hh
    rw [printedPairEdgeMode_beforeSplit (le_refl k.1)] at hh
    simp only [PairWindowSpec.bitOwner] at hh
    obtain ⟨hUpper,hLower⟩ := PrintedPairBitOwner.ordinary.inj hh
    have hCol : j=n := by simpa [PairWindowSpec.vertexOwner,hq] using hLower
    simp only [U.splitPhysicalName_respectsLocalOwners S k l b c i m hUpper,hCol]
  · simp [U.splitPhysicalName_middleSwitch S gap k i,
      U.switchWholeTower_perm_belowSplit S k q hq]

def incomingPhysicalNameOnQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q : Rank a) (h : q.1+1=k.1) :
    U.BitQuotient S k q k h→PrintedExtendedJunctionBit :=
  Quot.lift (fun s=>.incoming (U.splitPhysicalName S k (s.1,s.2.1,s.2.2.1)) s.2.2.2)
    (U.incomingPhysicalName_compatible S gap k q h)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.incomingPhysicalNameOnQuotient

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def actualEndpointNextOwner (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (i j : ℕ) :
    PrintedThreeTowerBit :=
  let P := U.endpointPair l
  let y := U.endpointSuccessorPosition S k q hq l j
  let a' := (scheduleNode S q).physicalParentCode y.1
  let row := U.endpointBitRow l a' y.2
  if e : P.extra l=true then
    .upperEndpoint true l row (P.extraClassKey S k r hr l e i,(P.extraDigitRaw S k r hr l e i).2)
  else .endpointAbove l row i

def actualMiddleNextOwner (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (l : Bool) (i j : ℕ) : PrintedThreeTowerBit :=
  let y := U.middleSuccessorPosition S k q hq l j
  let a' := (scheduleNode S q).physicalParentCode y.1
  .middleAbove (U.bitRow a' y.2)
    (if l then ((U.switchWholeTower S k).perm r).symm i else i)

def nextPhysicalBitName (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) : BitSite→PrintedThreeTowerBit
  | (false,false,i,j) => U.actualEndpointNextOwner S k q r hq hr false i j
  | (false,true,i,j) => U.actualMiddleNextOwner S k q r hq false i j
  | (true,false,i,j) => U.actualMiddleNextOwner S k q r hq true i j
  | (true,true,i,j) => U.actualEndpointNextOwner S k q r hq hr true i j

theorem nextPhysicalBitName_extraCommon (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l b : Bool) (i j : ℕ)
    (he : (U.endpointPair l).extra b=true)
    (hs : ((U.endpointPair l).classDigitRaw S k q hq b j).1.1=.twoSided) :
    U.nextPhysicalBitName S k q r hq hr (l,b,i,j) =
      .extraCommon b ((U.endpointPair l).firstClassKey S k q hq b j |>.1,
          true,((U.endpointPair l).firstClassKey S k q hq b j).2.2)
        ((U.endpointPair l).extraClassKey S k r hr b he i) := by
  have hb : b=l := by
    cases l <;> cases b <;> simp_all [endpointPair,U.no_extra_on_middle_left,U.no_extra_on_middle_right]
  subst b
  have ee : U.nextPhysicalBitName S k q r hq hr (l,l,i,j)=U.actualEndpointNextOwner S k q r hq hr l i j := by
    cases l <;> rfl
  rw [ee]
  dsimp only [actualEndpointNextOwner]
  rw [dite_eq_left he]
  dsimp only [PrintedThreeTowerBit.upperEndpoint,ite_eq_left rfl]
  simp only [endpointBitRow,endpointClassOn,U.endpointSuccessorPosition_raw S k q hq l j,
    middleIncidentCode,hs,decide_true,ite_eq_left,PairWindowSpec.firstClassKey,firstSuccessorClassOwner]
  rfl

theorem nextPhysicalBitName_respectsLocalOwners (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (l b c : Bool) (i j m n : ℕ)
    (e : (U.endpointPair l).bitOwner S k q r (printedPairEdgeMode k q r h) b i j =
      (U.endpointPair l).bitOwner S k q r (printedPairEdgeMode k q r h) c m n) :
    U.nextPhysicalBitName S k q r hq hr (l,b,i,j)=U.nextPhysicalBitName S k q r hq hr (l,c,m,n) := by
  let P := U.endpointPair l
  have hqGt : k.1<q.1 := (lt_add_one _).trans_eq hq.symm
  have hrGt : k.1<r.1 := hqGt.trans ((lt_add_one _).trans_eq h)
  have hNextNotFirst : r.1≠k.1+1 := fun ee=>(lt_add_one q.1).ne ((ee.trans hq.symm).symm.trans h.symm)
  have hside (v : Rank a) (hv : k.1<v.1) (s : Bool) (i : ℕ) :
      P.vertexOwner S k v s i=.side s i := by
    have hn : v≠k := fun e=>hv.ne (congrArg Subtype.val e).symm
    simp [PairWindowSpec.vertexOwner,not_lt_of_ge hv.le,hn]
  change P.bitOwner S k q r (printedPairEdgeMode k q r h) b i j =
    P.bitOwner S k q r (printedPairEdgeMode k q r h) c m n at e
  unfold printedPairEdgeMode at e
  rw [dite_eq_right hNextNotFirst,dite_eq_left hr] at e
  by_cases hb : P.extra b=true ∧ (P.classDigitRaw S k q hq b j).1.1=.twoSided
  · by_cases hc : P.extra c=true ∧ (P.classDigitRaw S k q hq c n).1.1=.twoSided
    · simp only [PairWindowSpec.bitOwner,dite_eq_left hb,dite_eq_left hc,hside q hqGt] at e
      obtain ⟨eS,eK,eL⟩ := PrintedPairBitOwner.extraCommon.inj e
      have eJ := (PrintedVertexOwner.side.inj eL).2
      subst c n
      rw [U.nextPhysicalBitName_extraCommon S k q r hq hr l b i j hb.1 hb.2,
        U.nextPhysicalBitName_extraCommon S k q r hq hr l b m j hc.1 hc.2,eK]
    · simp only [PairWindowSpec.bitOwner,dite_eq_left hb,dite_eq_right hc,reduceCtorEq] at e
  · by_cases hc : P.extra c=true ∧ (P.classDigitRaw S k q hq c n).1.1=.twoSided
    · simp only [PairWindowSpec.bitOwner,dite_eq_right hb,dite_eq_left hc,reduceCtorEq] at e
    · simp only [PairWindowSpec.bitOwner,dite_eq_right hb,dite_eq_right hc,hside q hqGt,hside r hrGt] at e
      obtain ⟨eu,el⟩ := PrintedPairBitOwner.ordinary.inj e
      obtain ⟨eb,ei⟩ := PrintedVertexOwner.side.inj eu
      have ej := (PrintedVertexOwner.side.inj el).2
      subst c m n
      rfl

theorem nextPhysicalBitName_middleSwitch (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (i j : ℕ) :
    U.nextPhysicalBitName S k q r hq hr (false,true,i,j)=
      U.nextPhysicalBitName S k q r hq hr
        (true,false,(U.switchWholeTower S k).perm r i,(U.switchWholeTower S k).perm q j) := by
  change U.actualMiddleNextOwner S k q r hq false i j =
    U.actualMiddleNextOwner S k q r hq true
        ((U.switchWholeTower S k).perm r i) ((U.switchWholeTower S k).perm q j)
  dsimp only [actualMiddleNextOwner]
  rw [U.middleSuccessorPosition_switch S gap k q hq j]
  simp

def nextPhysicalNameOnQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) :
    U.BitQuotient S k q r h→PrintedThreeTowerBit :=
  Quot.lift (U.nextPhysicalBitName S k q r hq hr) (fun s t he=>by
    rcases he with hOwner|⟨i,j,rfl,rfl⟩
    · rcases s with ⟨l,b,i,j⟩
      rcases t with ⟨l',c,m,n⟩
      have hh : l=l' := congrArg Prod.fst hOwner
      subst l'
      exact U.nextPhysicalBitName_respectsLocalOwners S k q r h hq hr l b c i j m n
        (congrArg Prod.snd hOwner)
    · exact U.nextPhysicalBitName_middleSwitch S gap k q r hq hr i j)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.nextPhysicalNameOnQuotient

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

abbrev VertexSite := Bool×Bool×ℕ

def vertexSiteOwner (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (s : VertexSite) : Bool×PrintedVertexOwner :=
  (s.1,(U.endpointPair s.1).vertexOwner S k r s.2.1 s.2.2)

def vertexSiteStep (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (s t : VertexSite) : Prop :=
  U.vertexSiteOwner S k r s=U.vertexSiteOwner S k r t ∨
    ∃ i : ℕ,s=(false,true,i) ∧ t=(true,false,(U.switchWholeTower S k).perm r i)

abbrev VertexQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) :=
  Quot (U.vertexSiteStep S k r)

theorem vertexQuotient_shared (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (l b c : Bool) (i j : ℕ)
    (e : (U.endpointPair l).vertexOwner S k r b i=(U.endpointPair l).vertexOwner S k r c j) :
    Quot.mk (U.vertexSiteStep S k r) (l,b,i)=Quot.mk (U.vertexSiteStep S k r) (l,c,j) :=
  Quot.sound (Or.inl (Prod.ext rfl e))

theorem vertexQuotient_middle (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (i : ℕ) :
    Quot.mk (U.vertexSiteStep S k r) (false,true,i)=
      Quot.mk (U.vertexSiteStep S k r) (true,false,(U.switchWholeTower S k).perm r i) :=
  Quot.sound (Or.inr ⟨i,rfl,rfl⟩)

/-- The middle path coordinate itself is not equal across raw leg
numberings above the split. On or below the split every rung is
fixed, and the path transport really is identity. -/
theorem switchWholeTower_path_fixed (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : IsSuccLimit r.1) (h : r.1≤k.1) (x : ℕ→ℕ) :
    (U.switchWholeTower S k).paths r hr (scheduleLadder L r hr) (S.words r)
      (scheduleShape_limit S r hr) x=x := by
  funext n
  have e := (U.switchWholeTower S k).path r hr (scheduleLadder L r hr) (S.words r)
    (scheduleShape_limit S r hr) x n
  rw [U.switchWholeTower_perm_belowSplit S k _ ((scheduleLadder L r hr n).2.trans_le h)] at e
  change prefixRead n (S.words r n)
      ((U.switchWholeTower S k).paths r hr (scheduleLadder L r hr) (S.words r)
        (scheduleShape_limit S r hr) x)=prefixRead n (S.words r n) x at e
  unfold prefixRead at e
  exact congrFun ((S.words r n).injective e) ⟨n,Nat.lt_succ_self _⟩

abbrev GlobalPayloads (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :=
  ∀ r : Rank a,r.1=0→U.VertexQuotient S k r→PrintedCantor

abbrev GlobalPaths (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :=
  ∀ r : Rank a,IsSuccLimit r.1→U.VertexQuotient S k r→ℕ→ℕ

structure GlobalDiagramFields (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) where
  bits : U.GlobalBits S k
  payload : U.GlobalPayloads S k
  paths : U.GlobalPaths S k

def GlobalDiagramFields.rawPath {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (r : Rank a) (hr : IsSuccLimit r.1) (l b : Bool) (i : ℕ) : ℕ→ℕ :=
  let x := A.paths r hr (Quot.mk _ (l,b,i))
  if l && !b then
    (U.switchWholeTower S k).paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr) x
  else x

theorem GlobalDiagramFields.rawPath_shared {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (r : Rank a) (hr : IsSuccLimit r.1) (l b c : Bool) (i j : ℕ)
    (e : (U.endpointPair l).vertexOwner S k r b i=(U.endpointPair l).vertexOwner S k r c j) :
    A.rawPath r hr l b i=A.rawPath r hr l c j := by
  have hQ := U.vertexQuotient_shared S k r l b c i j e
  by_cases hbc : b=c
  · subst c
    unfold GlobalDiagramFields.rawPath
    rw [hQ]
  · have hk := (U.endpointPair l).vertexOwner_rank_le_of_cross S k r b c i j hbc e
    simp only [GlobalDiagramFields.rawPath,U.switchWholeTower_path_fixed S k r hr hk,ite_self]
    rw [hQ]

def GlobalDiagramFields.rawEntry {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (l b : Bool) (r : Rank a) (i : ℕ)
    (c : Shape r) : c.Entry :=
  match c with
  | .base h => A.payload r h (Quot.mk _ (l,b,i))
  | .limit h .. => A.rawPath r h l b i
  | .successor q h _ => fun j=>A.bits.atSite q.1 r h (l,b,i,j)

def GlobalDiagramFields.rawDiagram {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (l b : Bool) : Diagram (printedDiagramSpec S) :=
  fun r i=>A.rawEntry l b r i ((printedDiagramSpec S).shape r)

theorem GlobalDiagramFields.cast_rawDiagram {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (l b : Bool) (r : Rank a) (i : ℕ)
    (c : Shape r) (e : (printedDiagramSpec S).shape r=c) :
    Eq.mp (congrArg Shape.Entry e) (A.rawDiagram l b r i)=A.rawEntry l b r i c := by
  subst c
  rfl

theorem GlobalDiagramFields.compatibleLeg {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) (l : Bool) :
    (U.endpointPair l).PhysicalPairCompatible S k (A.rawDiagram l) := by
  intro X Y he
  cases X with
  | base b r h i =>
    cases Y with
    | base c t h' j =>
      have er := (PrintedPairOwner.base.inj he).1
      subst t
      have hcast : congrArg PrintedPairOwner.Fibre he=(rfl : PrintedCantor=PrintedCantor) :=
        Subsingleton.elim _ _
      have h1 := U.vertexQuotient_shared S k r l b c i j (PrintedPairOwner.base.inj he).2
      have hs := shape_at_base ((printedDiagramSpec S).shape r) h
      rw [occurrenceReadRaw_base _ S k _ b r h i hs,occurrenceReadRaw_base _ S k _ c r h j hs,
        A.cast_rawDiagram l b r i _ hs,A.cast_rawDiagram l c r j _ hs]
      change Eq.mp (congrArg PrintedPairOwner.Fibre he) (A.payload r h (Quot.mk _ (l,b,i)))=
        A.payload r h (Quot.mk _ (l,c,j))
      exact (congrArg (fun e : PrintedCantor=PrintedCantor=>Eq.mp e (A.payload r h (Quot.mk _ (l,b,i)))) hcast).trans
        (congrArg (A.payload r h) h1)
    | path | bit => cases he
  | path b r h i =>
    cases Y with
    | path c t h' j =>
      have er := (PrintedPairOwner.path.inj he).1
      subst t
      have hcast : congrArg PrintedPairOwner.Fibre he=(rfl : (ℕ→ℕ)=(ℕ→ℕ)) :=
        Subsingleton.elim _ _
      have hs := scheduleShape_limit S r h
      rw [occurrenceReadRaw_path _ S k _ b r h i _ _ hs,occurrenceReadRaw_path _ S k _ c r h j _ _ hs,
        A.cast_rawDiagram l b r i _ hs,A.cast_rawDiagram l c r j _ hs]
      change Eq.mp (congrArg PrintedPairOwner.Fibre he) (A.rawPath r h l b i)=A.rawPath r h l c j
      exact (congrArg (fun e : (ℕ→ℕ)=(ℕ→ℕ)=>Eq.mp e (A.rawPath r h l b i)) hcast).trans
        (A.rawPath_shared r h l b c i j (PrintedPairOwner.path.inj he).2)
    | base | bit => cases he
  | bit b q r h i j =>
    cases Y with
    | bit c q' t h' m n =>
      have er := (PrintedPairOwner.bit.inj he).1
      subst t
      have eq := occurrencePredUnique h h'
      subst q'
      have hcast : congrArg PrintedPairOwner.Fibre he=(rfl : Bool=Bool) := Subsingleton.elim _ _
      obtain ⟨p,hq,hs⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
      rw [occurrenceReadRaw_bit _ S k _ b r ⟨q,hq⟩ h i j p hs,
        occurrenceReadRaw_bit _ S k _ c r ⟨q,hq⟩ h m n p hs,A.cast_rawDiagram l b r i _ hs,
        A.cast_rawDiagram l c r m _ hs]
      change Eq.mp (congrArg PrintedPairOwner.Fibre he) (A.bits.atSite q r h (l,b,i,j))=
        A.bits.atSite q r h (l,c,m,n)
      exact (congrArg (fun e : Bool=Bool=>Eq.mp e (A.bits.atSite q r h (l,b,i,j))) hcast).trans
        (A.bits.equalOwners q r h _ _ (Prod.ext rfl (PrintedPairOwner.bit.inj he).2))
    | base | path => cases he

theorem GlobalDiagramFields.middleRaw {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) :
    (U.switchWholeTower S k).map (A.rawDiagram false true)=A.rawDiagram true false := by
  let F := U.switchWholeTower S k
  funext r i
  let j := (F.perm r).symm i
  have eh : (F.perm r) j=i := (F.perm r).apply_symm_apply i
  rw [←eh]
  let D := printedDiagramSpec S
  have hC (c : Shape r) (hc : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry hc) (F.map (A.rawDiagram false true) r (F.perm r j)) =
        Eq.mp (congrArg Shape.Entry hc) (A.rawDiagram true false r (F.perm r j)) := by
    rw [F.cast_map_entry r c hc,A.cast_rawDiagram false true r j c hc,
      A.cast_rawDiagram true false r (F.perm r j) c hc]
    have hQ := U.vertexQuotient_middle S k r j
    cases c with
    | base hh =>
      change A.payload r hh (Quot.mk _ (false,true,j))=
        A.payload r hh (Quot.mk _ (true,false,F.perm r j))
      rw [hQ]
    | limit hh ladder codes =>
      have e : Shape.limit hh ladder codes =
          Shape.limit hh (scheduleLadder L r hh) (S.words r) :=
        hc.symm.trans (scheduleShape_limit S r hh)
      cases e
      change F.paths r hh (scheduleLadder L r hh) (S.words r) (scheduleShape_limit S r hh)
        (A.paths r hh (Quot.mk _ (false,true,j))) =
        F.paths r hh (scheduleLadder L r hh) (S.words r) (scheduleShape_limit S r hh)
          (A.paths r hh (Quot.mk _ (true,false,F.perm r j)))
      rw [hQ]
    | successor q h p =>
      funext n
      let j' := (F.perm q.1).symm n
      change A.bits.atSite q.1 r h (false,true,j,j')=A.bits.atSite q.1 r h (true,false,F.perm r j,n)
      rw [A.bits.middleSwitch q.1 r h j j']
      exact congrArg (fun m=>A.bits.atSite q.1 r h (true,false,F.perm r j,m))
        ((F.perm q.1).apply_symm_apply n)
  exact hC _ rfl

def GlobalDiagramFields.actualAmalgam {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (A : U.GlobalDiagramFields S k) : U.ActualAmalgam S k := by
  let x := U.leftPair.chartFromCompatible S k (A.rawDiagram false)
  let y := U.rightPair.chartFromCompatible S k (A.rawDiagram true)
  refine ⟨(x,y),?_⟩
  change (U.switchWholeTower S k).map (U.leftPair.exactChartDiagram S k true x)=
    U.rightPair.exactChartDiagram S k false y
  rw [U.leftPair.chartFromCompatible_reads S k _ (A.compatibleLeg false),
    U.rightPair.chartFromCompatible_reads S k _ (A.compatibleLeg true)]
  exact A.middleRaw

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.GlobalDiagramFields.actualAmalgam

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def middleVertexOwner (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l : Bool) (i : ℕ) : PrintedVertexOwner :=
  match l with
  | false => U.leftPair.vertexOwner S k r true i
  | true => U.rightPair.vertexOwner S k r false ((U.switchWholeTower S k).perm r i)

theorem middleVertexOwner_injective (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l : Bool) : Injective (U.middleVertexOwner S k r l) := by
  cases l
  · exact U.leftPair.vertexOwner_injectiveOnSide S k r true
  · exact (U.rightPair.vertexOwner_injectiveOnSide S k r false).comp ((U.switchWholeTower S k).perm r).injective

def physicalVertexToken (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l : Bool) (c : PrintedVertexOwner) : ℕ ⊕ (Bool×PrintedVertexOwner) :=
  if he : ∃ i,U.middleVertexOwner S k r l i=c then .inl he.choose
  else .inr (l,c)

theorem physicalVertexToken_middle (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l : Bool) (i : ℕ) :
    U.physicalVertexToken S k r l (U.middleVertexOwner S k r l i)=.inl i := by
  let he : ∃ j,U.middleVertexOwner S k r l j=U.middleVertexOwner S k r l i := ⟨i,rfl⟩
  unfold physicalVertexToken
  rw [dite_eq_left he]
  exact congrArg Sum.inl (U.middleVertexOwner_injective S k r l he.choose_spec)

theorem physicalVertexToken_injective (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l : Bool) : Injective (U.physicalVertexToken S k r l) := by
  intro c c' h
  unfold physicalVertexToken at h
  split at h <;> split at h
  · rename_i u v
    have e := Sum.inl.inj h
    exact u.choose_spec.symm.trans (e ▸ v.choose_spec)
  · cases h
  · cases h
  · exact congrArg Prod.snd (Sum.inr.inj h)

def physicalVertexTokenOfSite (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (s : VertexSite) : ℕ ⊕ (Bool×PrintedVertexOwner) :=
  U.physicalVertexToken S k r s.1 ((U.endpointPair s.1).vertexOwner S k r s.2.1 s.2.2)

theorem physicalVertexTokenOfSite_respects (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (s t : VertexSite) (e : U.vertexSiteStep S k r s t) :
    U.physicalVertexTokenOfSite S k r s=U.physicalVertexTokenOfSite S k r t := by
  rcases e with he|⟨i,rfl,rfl⟩
  · exact congrArg (fun v : Bool×PrintedVertexOwner=>U.physicalVertexToken S k r v.1 v.2) he
  · exact (U.physicalVertexToken_middle S k r false i).trans
      (U.physicalVertexToken_middle S k r true i).symm

def physicalVertexTokenOfQuotient (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) :
    U.VertexQuotient S k r→ℕ ⊕ (Bool×PrintedVertexOwner) :=
  Quot.lift (U.physicalVertexTokenOfSite S k r) (U.physicalVertexTokenOfSite_respects S k r)

/-- Gluing the left and right charts along the genuinely injective
middle owner roster creates no extra vertex identifications in
either adjacent pair. This includes all payloads and all limit
path slots at arbitrary addresses. -/
theorem vertexQuotient_reflectsLocalOwners (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (l b c : Bool) (i j : ℕ)
    (h : Quot.mk (U.vertexSiteStep S k r) (l,b,i)=Quot.mk (U.vertexSiteStep S k r) (l,c,j)) :
    (U.endpointPair l).vertexOwner S k r b i=(U.endpointPair l).vertexOwner S k r c j :=
  U.physicalVertexToken_injective S k r l (congrArg (U.physicalVertexTokenOfQuotient S k r) h)

theorem physicalVertexToken_crossOnlyMiddle (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (c d : PrintedVertexOwner)
    (h : U.physicalVertexToken S k r false c=U.physicalVertexToken S k r true d) :
    ∃ i,U.middleVertexOwner S k r false i=c ∧ U.middleVertexOwner S k r true i=d := by
  unfold physicalVertexToken at h
  split at h <;> split at h
  · rename_i u v
    have e := Sum.inl.inj h
    exact ⟨u.choose,u.choose_spec,e ▸ v.choose_spec⟩
  · cases h
  · cases h
  · cases h

theorem vertexQuotient_independent_endpoints_gt (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : k.1<r.1) (i j : ℕ) :
    Quot.mk (U.vertexSiteStep S k r) (false,false,i)≠Quot.mk (U.vertexSiteStep S k r) (true,true,j) := by
  intro h
  obtain ⟨n,he,_⟩ := U.physicalVertexToken_crossOnlyMiddle S k r _ _
    (congrArg (U.physicalVertexTokenOfQuotient S k r) h)
  exact (not_le_of_gt hr) (U.leftPair.vertexOwner_rank_le_of_cross S k r true false n i (by decide) he)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.vertexQuotient_reflectsLocalOwners
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.vertexQuotient_independent_endpoints_gt

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem crossOwnerAtSplit_common {P : PairWindowSpec} (S : PrintedSchedule L a) (k : Rank a)
    (b c : Bool) (i j : ℕ) (hbc : b≠c)
    (he : P.vertexOwner S k k b i=P.vertexOwner S k k c j) :
    ∃ n,(P.splitDigitRaw S k b i).1=.inl n ∧ (P.splitDigitRaw S k c j).1=.inl n := by
  cases hi : (P.splitDigitRaw S k b i).1 with
  | inl n =>
    cases hj : (P.splitDigitRaw S k c j).1 with
    | inl m =>
      have hm : n=m := by simpa [PairWindowSpec.vertexOwner,hi,hj] using
        (show n=m from by
          unfold PairWindowSpec.vertexOwner at he
          rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl,hi,hj] at he
          exact (PrintedVertexOwner.sharedSplit.inj he).2)
      subst m
      exact ⟨n,rfl,rfl⟩
    | inr m => simp [PairWindowSpec.vertexOwner,hi,hj] at he
  | inr n =>
    cases hj : (P.splitDigitRaw S k c j).1 with
    | inl m => simp [PairWindowSpec.vertexOwner,hi,hj] at he
    | inr m =>
      unfold PairWindowSpec.vertexOwner at he
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl,hi,hj] at he
      exact (hbc ((PrintedVertexOwner.side.inj he).1)).elim

/-- At the split the independent endpoints have disjoint physical
vertex reservoirs: left may share C1 with the middle and right C2,
but the exact whole-tree switch never aliases C1 and C2. -/
theorem vertexQuotient_independent_endpoints_at (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (i j : ℕ) :
    Quot.mk (U.vertexSiteStep S k k) (false,false,i)≠Quot.mk (U.vertexSiteStep S k k) (true,true,j) := by
  intro h
  obtain ⟨n,hL,hR⟩ := U.physicalVertexToken_crossOnlyMiddle S k k _ _
    (congrArg (U.physicalVertexTokenOfQuotient S k k) h)
  obtain ⟨l,hl,_⟩ := crossOwnerAtSplit_common S k true false n i (by decide) hL
  obtain ⟨r,hr,_⟩ := crossOwnerAtSplit_common S k false true
    ((U.switchWholeTower S k).perm k n) j (by decide) hR
  have eL := U.middleSplitPosition_left_of_common S k n l hl
  have eR := U.middleSplitPosition_right_of_common S k ((U.switchWholeTower S k).perm k n) r hr
  rw [U.middleSplitPosition_switch S gap k n,eL] at eR
  cases eR

theorem vertexQuotient_independent_endpoints_below (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1<k.1) (i j : ℕ) :
    Quot.mk (U.vertexSiteStep S k r) (false,false,i)=Quot.mk (U.vertexSiteStep S k r) (true,true,j) ↔ i=j := by
  constructor
  · intro h
    obtain ⟨n,hL,hR⟩ := U.physicalVertexToken_crossOnlyMiddle S k r _ _
      (congrArg (U.physicalVertexTokenOfQuotient S k r) h)
    have eL : n=i := by simpa [middleVertexOwner,PairWindowSpec.vertexOwner,hr] using hL
    have eR : n=j := by simpa [middleVertexOwner,PairWindowSpec.vertexOwner,hr,
      U.switchWholeTower_perm_belowSplit S k r hr] using hR
    exact eL.symm.trans eR
  · rintro rfl
    have eL := U.vertexQuotient_shared S k r false false true i i (by simp [endpointPair,PairWindowSpec.vertexOwner,hr])
    have eM := U.vertexQuotient_middle S k r i
    rw [U.switchWholeTower_perm_belowSplit S k r hr] at eM
    have eR := U.vertexQuotient_shared S k r true false true i i (by simp [endpointPair,PairWindowSpec.vertexOwner,hr])
    exact eL.trans (eM.trans eR)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.vertexQuotient_independent_endpoints_at
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.vertexQuotient_independent_endpoints_below

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- One fresh integer simultaneously tests finitely many independent
bit, payload and path coordinates. The coordinate types may vary.
The index witness is on PHYSICAL owners, not merely raw leg names. -/
theorem printedMixedFreshTrial_residual {I : Type u} {F : Type v} [Finite F]
    (A : I→Type w) [∀ i,TopologicalSpace (A i)]
    (q : ℕ→F→I) (s : ∀ n j,Set (A (q n j)))
    (hS : ∀ n j,IsOpen (s n j)) (hNotEmpty : ∀ n j,(s n j).Nonempty)
    (hInj : ∀ n,Injective (q n))
    (idx : I→ℕ) (hIndex : ∀ n j,idx (q n j)=n) (N : ℕ) :
    {d : ∀ i,A i | ∃ n≥N,∀ j,d (q n j)∈s n j}∈residual (∀ i,A i) := by
  apply residual_of_dense_open
  · let V (n : ℕ) := ⋂ j : F, (fun d : ∀ i,A i=>d (q n j)) ⁻¹' s n j
    have hV (n : ℕ) : IsOpen (V n) := by
      apply isOpen_iInter_of_finite
      intro j
      exact (hS n j).preimage (continuous_apply (q n j))
    have he : {d : ∀ i,A i | ∃ n≥N,∀ j,d (q n j)∈s n j}=
        ⋃ n : {n : ℕ // N≤n},V n.1 := by
      ext d
      simp only [mem_setOf_eq,mem_iUnion,V,mem_iInter,mem_preimage]
      exact ⟨fun ⟨n,hn,hj⟩=>⟨⟨n,hn⟩,hj⟩,fun ⟨n,hj⟩=>⟨n,n.2,hj⟩⟩
    rw [he]
    exact isOpen_iUnion fun n=>hV n.1
  · rw [dense_iff_inter_open]
    rintro O hO ⟨d,hd⟩
    have hn : O∈𝓝 d := hO.mem_nhds hd
    rw [nhds_pi,Filter.mem_pi'] at hn
    obtain ⟨K,V,hV,hKO⟩ := hn
    obtain ⟨M,hM⟩ := Finset.exists_nat_subset_range (K.image idx)
    let n := max M N
    have hf (j : F) : q n j∉K := by
      intro h
      have hi := hM (Finset.mem_image.mpr ⟨q n j,h,hIndex n j⟩)
      exact (not_lt_of_ge (le_max_left M N)) (Finset.mem_range.mp hi)
    let t (j : F) := (hNotEmpty n j).choose
    let d' (i : I) : A i :=
      if h : ∃ j,q n j=i then Eq.mp (congrArg A h.choose_spec) (t h.choose) else d i
    refine ⟨d',hKO ?_,n,le_max_right M N,?_⟩
    · intro i hi
      have he : ¬ ∃ j,q n j=i := by
        rintro ⟨j,rfl⟩
        exact hf j hi
      simpa only [d',dite_eq_right he] using mem_of_mem_nhds (hV i)
    · intro j
      have he : ∃ j',q n j'=q n j := ⟨j,rfl⟩
      have e : he.choose=j := hInj n he.choose_spec
      have inner : d' (q n j)=t j := by
        dsimp only [d']
        rw [dite_eq_left he]
        have ce (j' : F) (h' : q n j'=q n j) (e' : j'=j) :
            Eq.mp (congrArg A h') (t j')=t j := by
          subst j'
          rfl
        exact ce he.choose he.choose_spec e
      rw [inner]
      exact (hNotEmpty n j).choose_spec

theorem printedMixedFreshTrials_all {I : Type u} {T : Type v} [Countable T]
    (A : I→Type w) [∀ i,TopologicalSpace (A i)] (F : T→Type v) [∀ a,Finite (F a)]
    (q : ∀ a,ℕ→F a→I) (s : ∀ a n j,Set (A (q a n j)))
    (hS : ∀ a n j,IsOpen (s a n j)) (hNE : ∀ a n j,(s a n j).Nonempty)
    (hInj : ∀ a n,Injective (q a n))
    (idx : T→I→ℕ) (hIdx : ∀ a n j,idx a (q a n j)=n) :
    {d : ∀ i,A i | ∀ a N,∃ n≥N,∀ j,d (q a n j)∈s a n j}∈residual (∀ i,A i) := by
  refine eventually_countable_forall.mpr fun a=>eventually_countable_forall.mpr fun N=>?_
  exact printedMixedFreshTrial_residual A (q a) (s a) (hS a) (hNE a) (hInj a) (idx a) (hIdx a) N

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMixedFreshTrials_all

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def GlobalBits.useWindow (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) : U.GlobalBits S k := by
  intro q r h z
  by_cases h1 : r.1=k.1+1
  · have e : q=k := occurrencePredUnique h h1.symm
    subst q
    exact A (U.firstPhysicalNameOnQuotient S gap k r h1 z)
  · by_cases h2 : r.1=k.1+2
    · have ee : q.1+1=(k.1+1)+1 := h.trans (by rw [h2,add_assoc,one_add_one_eq_two])
      have hq : q.1=k.1+1 := Order.succ_injective (by simpa only [Order.succ_eq_add_one] using ee)
      exact A (U.nextPhysicalNameOnQuotient S gap k q r h hq h2 z)
    · exact background q r h z

theorem GlobalBits.useWindow_first (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (r : Rank a) (h : r.1=k.1+1) (s : BitSite) :
    (background.useWindow gap A).atSite k r h.symm s=A (U.firstPhysicalBitName S k r h s) := by
  unfold GlobalBits.atSite GlobalBits.useWindow
  rw [dite_eq_left h]
  rfl

theorem GlobalBits.useWindow_next (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (s : BitSite) :
    (background.useWindow gap A).atSite q r h s=A (U.nextPhysicalBitName S k q r hq hr s) := by
  have h1 : r.1≠k.1+1 := by rw [hr,←one_add_one_eq_two,←add_assoc];exact (lt_add_one _).ne.symm
  unfold GlobalBits.atSite GlobalBits.useWindow
  rw [dite_eq_right h1,dite_eq_left hr]
  rfl

theorem firstPhysicalBitName_middle (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l : Bool) (i j : ℕ) :
    U.firstPhysicalBitName S k r h (l,!l,i,j)=U.actualMiddleFirstOwner S k r h l i j := by
  cases l <;> rfl

theorem nextPhysicalBitName_middle (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (i j : ℕ) :
    U.nextPhysicalBitName S k q r hq hr (l,!l,i,j)=U.actualMiddleNextOwner S k q r hq l i j := by
  cases l <;> rfl

theorem globalMiddleColumn_other (p n : ℕ) (b : Bool) :
    middlePhysicalColumn (middleGlobalSplit p (middlePhysicalColumn.symm (.inl (b,n)))) =
      .inl (b,Nat.pair p n) := by cases b <;> rfl

/-- Actual indexed lower port of the middle member trial, including
both the other common bank and the physically private D bank. -/
theorem middleMemberTrial_first_bit {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (r : Rank a) (h : r.1=k.1+1)
    (l : Bool) (p : (scheduleNode S r).physicalParent) (c : U.IncidentClass l) (j n : ℕ)
    (d : (scheduleNode S k).physicalParent) (w : ℕ) (b : Bool) :
    let i := (U.middleSuccessorPosition S k r h l).symm (p,U.trialMember l c j n)
    let col := if b then middlePhysicalColumn.symm (.inl (!l,w)) else .inr (.inr w)
    let u := (U.middleSplitPosition S k l).symm (d,col)
    let e : ℕ⊕ℕ⊕ℕ :=
      if b then .inl (Nat.pair ((scheduleNode S k).physicalParentCode d) w)
      else .inr (.inl (Nat.pair ((scheduleNode S k).physicalParentCode d) w))
    (background.useWindow gap A).atSite k r h.symm (l,!l,i,u) =
      A (printedMiddleMemberPort l true ((scheduleNode S r).physicalParentCode p)
        (U.incidentCode l c) j n e) := by
  dsimp only
  rw [background.useWindow_first gap A r h,U.firstPhysicalBitName_middle]
  simp only [actualMiddleFirstOwner,Equiv.apply_symm_apply]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    change A (PrintedThreeTowerBit.middlePrivate
      (U.bitRow ((scheduleNode S r).physicalParentCode p) (U.trialMember l c j n))
      (Nat.pair ((scheduleNode S k).physicalParentCode d) w))=_
    rw [U.trialMember_row]
    rfl
  · simp only [if_true,globalMiddleColumn_other,U.trialMember_row]
    exact congrArg A (printedMiddleMemberPort_on_lower l true
      ((scheduleNode S r).physicalParentCode p) (U.incidentCode l c) j n
      (Nat.pair ((scheduleNode S k).physicalParentCode d) w)).symm

/-- Actual next-rank port of the SAME middle-member trial. The input
upper index is in the physical left-middle numbering; its right
incarnation is the genuine scheduled tree switch. -/
theorem middleMemberTrial_next_bit {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (l : Bool) (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n t : ℕ) :
    let i := (U.middleSuccessorPosition S k q hq l).symm (p,U.trialMember l c j n)
    let t' := if l then (U.switchWholeTower S k).perm r t else t
    (background.useWindow gap A).atSite q r h (l,!l,t',i) =
      A (printedMiddleMemberPort l true ((scheduleNode S q).physicalParentCode p)
        (U.incidentCode l c) j n (.inr (.inr t))) := by
  dsimp only
  rw [background.useWindow_next gap A q r h hq hr,U.nextPhysicalBitName_middle]
  simp only [actualMiddleNextOwner,Equiv.apply_symm_apply]
  rw [U.trialMember_row]
  cases l <;> simp [printedMiddleMemberPort]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.middleMemberTrial_first_bit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.middleMemberTrial_next_bit

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

abbrev ActualMiddleFreePort (S : PrintedSchedule L a) (k : Rank a) :=
  ((scheduleNode S k).physicalParent×ℕ) ⊕ (((scheduleNode S k).physicalParent×ℕ) ⊕ ℕ)

def actualMiddleFreePortCode (S : PrintedSchedule L a) (k : Rank a) :
    ActualMiddleFreePort S k→ℕ⊕ℕ⊕ℕ :=
  let key (p : (scheduleNode S k).physicalParent×ℕ) :=
    Nat.pair ((scheduleNode S k).physicalParentCode p.1) p.2
  Sum.map key (Sum.map key id)

theorem actualMiddleFreePortCode_injective (S : PrintedSchedule L a) (k : Rank a) :
    Injective (actualMiddleFreePortCode S k) := by
  rintro (x|x|x) (y|y|y) e <;> simp [actualMiddleFreePortCode] at e ⊢
  · exact Prod.ext e.1 e.2
  · exact Prod.ext e.1 e.2
  · exact e

/-- One generic physical table supplies every finite experiment
needed to insert a middle member in either already fixed class.
All lower columns retain their actual scheduled parent addresses. -/
theorem residual_actualMiddlePortPatterns (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q : Rank a) :
    {A : PrintedThreeTowerBit→Bool |
      ∀ (l : Bool) (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j : ℕ)
        (J : Finset (ActualMiddleFreePort S k)) (bits : ↥J→Bool) (N : ℕ),
      ∃ n≥N,∀ e : ↥J,
        A (printedMiddleMemberPort l true ((scheduleNode S q).physicalParentCode p)
          (U.incidentCode l c) j n (actualMiddleFreePortCode S k e.1))=bits e}∈residual _ := by
  have : Countable (scheduleNode S k).physicalParent :=
    (scheduleNode S k).physicalParentCode.injective.countable
  have : Countable (scheduleNode S q).physicalParent :=
    (scheduleNode S q).physicalParentCode.injective.countable
  let T := Σ l : Bool, (scheduleNode S q).physicalParent × U.IncidentClass l × ℕ ×
    (Σ J : Finset (ActualMiddleFreePort S k),↥J→Bool) × ℕ
  have : Countable T := by dsimp [T,ActualMiddleFreePort]; infer_instance
  let f (x : T) (n : ℕ) (e : ↥x.2.2.2.2.1.1) :=
    printedMiddleMemberPort x.1 true ((scheduleNode S q).physicalParentCode x.2.1)
      (U.incidentCode x.1 x.2.2.1) x.2.2.2.1 n (actualMiddleFreePortCode S k e.1)
  have h : ∀ᶠ A : PrintedThreeTowerBit→Bool in residual _,∀ x : T,
      ∃ n≥x.2.2.2.2.2,∀ e,A (f x n e)=x.2.2.2.2.1.2 e := by
    refine eventually_countable_forall.mpr fun x=>?_
    let p := (scheduleNode S q).physicalParentCode x.2.1
    let c := U.incidentCode x.1 x.2.2.1
    have hinj (n : ℕ) : Injective (f x n) := by
      intro a b hab
      apply Subtype.val_injective
      apply actualMiddleFreePortCode_injective S k
      exact printedMiddleMemberPort_injective x.1 true p c x.2.2.2.1 n hab
    have hix (n : ℕ) (e : ↥x.2.2.2.2.1.1) :
        printedMiddleMemberTrialNumber x.1 (f x n e)=n :=
      printedMiddleMemberPort_trialNumber x.1 true p c x.2.2.2.1 n _
    have g := printedMixedFreshTrial_residual (fun _ : PrintedThreeTowerBit=>Bool)
      (f x) (fun _ e=>{x.2.2.2.2.1.2 e})
      (fun _ _=>isOpen_discrete _) (fun _ _=>Set.singleton_nonempty _)
      hinj (printedMiddleMemberTrialNumber x.1) hix x.2.2.2.2.2
    exact Filter.mem_of_superset g (fun A h=>by simpa only [mem_ofPred_eq,mem_singleton_iff] using h)
  exact h.mono (fun A h l p c j J bits N=>h ⟨l,p,c,j,⟨J,bits⟩,N⟩)

def actualMiddleTrialValue (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (c : U.IncidentClass l) (j n : ℕ) : ActualMiddleFreePort S k→Bool
  | .inl (d,w) =>
    let i := (U.middleSuccessorPosition S k q hq l).symm (p,U.trialMember l c j n)
    let u := (U.middleSplitPosition S k l).symm (d,middlePhysicalColumn.symm (.inl (!l,w)))
    (background.useWindow gap A).atSite k q hq.symm (l,!l,i,u)
  | .inr (.inl (d,w)) =>
    let i := (U.middleSuccessorPosition S k q hq l).symm (p,U.trialMember l c j n)
    let u := (U.middleSplitPosition S k l).symm (d,.inr (.inr w))
    (background.useWindow gap A).atSite k q hq.symm (l,!l,i,u)
  | .inr (.inr t) =>
    let i := (U.middleSuccessorPosition S k q hq l).symm (p,U.trialMember l c j n)
    let t' := if l then (U.switchWholeTower S k).perm r t else t
    (background.useWindow gap A).atSite q r h (l,!l,t',i)

theorem actualMiddleTrialValue_reads (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (c : U.IncidentClass l) (j n : ℕ) (e : ActualMiddleFreePort S k) :
    actualMiddleTrialValue background gap A q r h hq hr l p c j n e =
      A (printedMiddleMemberPort l true ((scheduleNode S q).physicalParentCode p)
        (U.incidentCode l c) j n (actualMiddleFreePortCode S k e)) := by
  rcases e with ⟨d,w⟩|⟨d,w⟩|t
  · exact middleMemberTrial_first_bit background gap A q hq l p c j n d w true
  · exact middleMemberTrial_first_bit background gap A q hq l p c j n d w false
  · exact middleMemberTrial_next_bit background gap A q r h hq hr l p c j n t

theorem residual_actualMiddleMemberTrials (background : U.GlobalBits S k)
    (gap : PrintedWidthTwo (L:=L) a) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) :
    {A : PrintedThreeTowerBit→Bool |
      ∀ (l : Bool) (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j : ℕ)
        (J : Finset (ActualMiddleFreePort S k)) (bits : ↥J→Bool) (N : ℕ),
      ∃ n≥N,∀ e : ↥J,
        actualMiddleTrialValue background gap A q r h hq hr l p c j n e.1=bits e}∈residual _ :=
  Filter.mem_of_superset (residual_actualMiddlePortPatterns U S k q) (fun A hA l p c j J bits N=>by
    obtain ⟨n,hn,hN⟩ := hA l p c j J bits N
    exact ⟨n,hn,fun e=>(actualMiddleTrialValue_reads background gap A q r h hq hr l p c j n e.1).trans
      (hN e)⟩)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.residual_actualMiddleMemberTrials

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def endpointMemberInClass (U : CommonMiddleWindow) (l : Bool)
    (hp : (U.endpointPair l).privatePart l=true) (c : U.EndpointClass l) (n : ℕ) :
    U.EndpointMember l :=
  ⟨c.1,c.2,classMemberRaw c.1.1 (fun b=>!((U.endpointPair l).privatePart b)) l c.1.2.2
    (by simp [hp]) n⟩

theorem localMemberIndex_raw (k : SplitClassKind) (sing : Bool→Bool) (b : Bool)
    (hi : k.incident b=true) (hn : sing b=false) (n : ℕ) :
    printedLocalMemberIndex hi (classMemberRaw k sing b hi hn n)=n := by
  unfold printedLocalMemberIndex classMemberRaw
  rw [dite_eq_right (fun h : sing b=true=>Bool.false_ne_true (hn.symm.trans h))]
  have hcast : ℕ=printedMemberOnSide k sing b := by simp [printedMemberOnSide,hi,hn]
  change (Equiv.cast hcast).symm ((Equiv.cast hcast) n)=n
  exact (Equiv.cast hcast).symm_apply_apply n

theorem endpointMemberInClass_row (U : CommonMiddleWindow) (l : Bool)
    (hp : (U.endpointPair l).privatePart l=true) (c : U.EndpointClass l) (a n : ℕ) :
    U.endpointBitRow l a (U.endpointMemberInClass l hp c n) =
      ((a,(middleIncidentCode c).1,(middleIncidentCode c).2),n) := by
  dsimp only [endpointBitRow,endpointMemberInClass,endpointClassOn]
  rw [localMemberIndex_raw]

theorem firstPhysicalBitName_endpoint (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l : Bool) (i j : ℕ) :
    U.firstPhysicalBitName S k r h (l,l,i,j)=U.actualEndpointFirstOwner S k r h l i j := by
  cases l <;> rfl

theorem nextPhysicalBitName_endpoint (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (i j : ℕ) :
    U.nextPhysicalBitName S k q r hq hr (l,l,i,j)=U.actualEndpointNextOwner S k q r hq hr l i j := by
  cases l <;> rfl

variable {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}

theorem endpointMemberTrial_first_bit (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (r : Rank a) (h : r.1=k.1+1) (l : Bool)
    (hP : (U.endpointPair l).privatePart l=true) (p : (scheduleNode S r).physicalParent)
    (c : U.EndpointClass l) (n : ℕ) (d : (scheduleNode S k).physicalParent) (w : ℕ) :
    let i := (U.endpointSuccessorPosition S k r h l).symm (p,U.endpointMemberInClass l hP c n)
    let col : U.EndpointSplit l := ⟨.inr w,hP⟩
    let j := (U.endpointSplitPosition S k l).symm (d,col)
    (background.useWindow gap A).atSite k r h.symm (l,l,i,j)=
      A (.endpointPrivate l (((scheduleNode S r).physicalParentCode p,(middleIncidentCode c).1,
          (middleIncidentCode c).2),n) (Nat.pair ((scheduleNode S k).physicalParentCode d) w)) := by
  dsimp only
  rw [background.useWindow_first gap A r h,U.firstPhysicalBitName_endpoint]
  simp only [actualEndpointFirstOwner,Equiv.apply_symm_apply,U.endpointMemberInClass_row]
  rfl

theorem endpointMemberTrial_next_bit (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool)
    (hP : (U.endpointPair l).privatePart l=true) (p : (scheduleNode S q).physicalParent)
    (c : U.EndpointClass l) (n t : ℕ) :
    let j := (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberInClass l hP c n)
    (background.useWindow gap A).atSite q r h (l,l,t,j)=
      A (.endpointAbove l (((scheduleNode S q).physicalParentCode p,(middleIncidentCode c).1,
          (middleIncidentCode c).2),n) t) := by
  dsimp only
  rw [background.useWindow_next gap A q r h hq hr,U.nextPhysicalBitName_endpoint]
  have hf : ¬(U.endpointPair l).extra l=true := by simp [PairWindowSpec.extra,hP]
  simp only [actualEndpointNextOwner,Equiv.apply_symm_apply,dite_eq_right hf,U.endpointMemberInClass_row]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointMemberTrial_first_bit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointMemberTrial_next_bit

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem printedCoordinateRestriction_open {I : Type u} {J : Type v}
    {X : Type w} [TopologicalSpace X] [Nonempty X] (e : I↪J) :
    IsOpenQuotientMap (fun x : J→X=>fun i=>x (e i)) := by
  let F := payloadSplit (fun _ : J=>X) (range e)
  let G := (Homeomorph.piCongrLeft (Y := fun _ : range e=>X)
    (Equiv.ofInjective e e.injective)).symm
  have h : (fun x : J→X=>fun i=>x (e i))=fun x=>G (F x).1 := rfl
  rw [h]
  exact ⟨fun x=>⟨F.symm (G.symm x,fun _=>Classical.choice (inferInstance : Nonempty X)),by simp⟩,
    G.continuous.comp (continuous_fst.comp F.continuous),
    G.isOpenMap.comp (isOpenMap_fst.comp F.isOpenMap)⟩

/-- A finite selected payload bank is independently sampled even
though the two complete adjacent-chart projections need not be
category-preserving. This is the only open map used for the
Kuratowski--Ulam conditions on fixed bottom data. -/
theorem printedPayloadSections_pull_to_physical_bank {I : Type u} {J : Type v} [Countable J]
    {X : Type w} [TopologicalSpace X] [Nonempty X] (K : J→Type v) [∀ j,BaireSpace (K j→X)]
    (e : ∀ j,K j↪I) (W : ∀ j,Set (K j→X))
    (hW : ∀ j,W j∈residual (K j→X)) :
    {d : I→X | ∀ j,(fun i=>d (e j i))∈W j}∈residual (I→X) := by
  apply eventually_countable_forall.mpr
  intro j
  exact residual_preimage_of_openQuotientMap (printedCoordinateRestriction_open (e j)) (hW j)

theorem printedPathFiber_fresh_in_neighborhood {α : Type u} [TopologicalSpace α] [Nontrivial α]
    (x : ℕ→α) {U : Set (ℕ→α)} (hU : U∈𝓝 x) :
    ∃ y∈U,y≠x := by
  have h := hU
  rw [nhds_pi,Filter.mem_pi'] at h
  obtain ⟨K,V,hV,hKU⟩ := h
  let n := K.sup id+1
  have hN : n∉K := fun hn=> (not_le_of_gt (Nat.lt_add_one _)) (Finset.le_sup (f:=id) hn)
  obtain ⟨y,hy⟩ := exists_ne (x n)
  let d := Function.update x n y
  refine ⟨d,hKU ?_,fun he=>hy ?_⟩
  · intro i hi
    have e : i≠n := fun e=>hN (e ▸ hi)
    simpa only [d,Function.update_of_ne e] using mem_of_mem_nhds (hV i)
  · simpa only [d,Function.update_self] using congrFun he n

theorem printedPathBank_genericDistinct {I : Type v} [Countable I]
    {α : Type u} [TopologicalSpace α] [T2Space α] [Nontrivial α] :
    {d : I→ℕ→α | Injective d}∈residual (I→ℕ→α) := by
  have hloc (i j : I) (hij : i≠j) :
      {d : I→ℕ→α | d i≠d j}∈residual (I→ℕ→α) := by
    apply residual_of_dense_open
    · exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
    · rw [dense_iff_inter_open]
      rintro O hO ⟨d,hd⟩
      by_cases he : d i≠d j
      · exact ⟨d,hd,he⟩
      have e : d i=d j := not_not.mp he
      have h := hO.mem_nhds hd
      rw [nhds_pi,Filter.mem_pi'] at h
      obtain ⟨K,V,hV,hKO⟩ := h
      obtain ⟨u,hu,hNe⟩ := printedPathFiber_fresh_in_neighborhood (d j) (hV j)
      let y := Function.update d j u
      refine ⟨y,hKO ?_,?_⟩
      · intro s hs
        by_cases hh : s=j
        · subst s
          simpa only [y,Function.update_self] using hu
        · simpa only [y,Function.update_of_ne hh] using mem_of_mem_nhds (hV s)
      · change Function.update d j u i≠Function.update d j u j
        rw [Function.update_of_ne hij,Function.update_self,e]
        exact hNe.symm
  have h : ∀ᶠ d : I→ℕ→α in residual _,∀ i j,i≠j→d i≠d j := by
    apply eventually_countable_forall.mpr
    intro i
    apply eventually_countable_forall.mpr
    intro j
    by_cases hij : i≠j
    · exact Filter.mem_of_superset (hloc i j hij) (fun _ he _=>he)
    · exact Eventually.of_forall (fun _ h=>False.elim (hij h))
  exact h.mono (fun d hd i j hE=>by by_contra hn;exact hd i j hn hE)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPayloadSections_pull_to_physical_bank
#print axioms InvariantsUniversality.Chapter4.Interval.printedPathBank_genericDistinct

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def endpointMemberZero (U : CommonMiddleWindow) (l : Bool) (c : U.EndpointClass l) :
    U.EndpointMember l :=
  ⟨c.1,c.2,printedLocalMemberZero c.1.2.2⟩

theorem endpointMemberZero_row (U : CommonMiddleWindow) (l : Bool) (c : U.EndpointClass l) (p : ℕ) :
    U.endpointBitRow l p (U.endpointMemberZero l c) =
      ((p,(middleIncidentCode c).1,(middleIncidentCode c).2),0) := by
  dsimp only [endpointBitRow,endpointMemberZero,endpointClassOn]
  rw [printedLocalMemberIndex_zero]

def endpointExtraPosition (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true) :
    ℕ ≃ (scheduleNode S r).physicalParent×ℕ×ℕ :=
  (actualPairRankPosition S (U.endpointPair l) k r l).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast
      (congrArg PairChildSpec.Digit ((U.endpointPair l).childAt_extra k r hr l he))))

theorem endpointExtraPosition_key_member (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true) (i : ℕ) :
    let z := U.endpointExtraPosition S k r hr l he i
    ((U.endpointPair l).extraClassKey S k r hr l he i,((U.endpointPair l).extraDigitRaw S k r hr l he i).2)=
      (((scheduleNode S r).physicalParentCode z.1,z.2.1),z.2.2) := rfl

variable {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}

theorem newEndpointFirstClass_lower_bit (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) (d : (scheduleNode S k).physicalParent) (w : ℕ) :
    let c : U.EndpointClass l := (κ,n)
    let i := (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberZero l c)
    let col : U.EndpointSplit l := ⟨.inl w,trivial⟩
    let j := (U.endpointSplitPosition S k l).symm (d,col)
    (background.useWindow gap A).atSite k q hq.symm (l,l,i,j)=
      A (.common l ((scheduleNode S q).physicalParentCode p)
        (.endpoint (decide (κ.1=.twoSided))) n (Nat.pair ((scheduleNode S k).physicalParentCode d) w)) := by
  dsimp only
  rw [background.useWindow_first gap A q hq,U.firstPhysicalBitName_endpoint]
  simp only [actualEndpointFirstOwner,Equiv.apply_symm_apply,U.endpointMemberZero_row]
  rfl

theorem newEndpointFirstClass_ordinary_upper_bit (background : U.GlobalBits S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedThreeTowerBit→Bool)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool)
    (hex : (U.endpointPair l).extra l=false)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l) (n t : ℕ) :
    let c : U.EndpointClass l := (κ,n)
    let j := (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberZero l c)
    (background.useWindow gap A).atSite q r h (l,l,t,j)=
      A (.endpointAbove l (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0) t) := by
  dsimp only
  rw [background.useWindow_next gap A q r h hq hr,U.nextPhysicalBitName_endpoint]
  have hf : ¬ (U.endpointPair l).extra l=true := by simp [hex]
  simp only [actualEndpointNextOwner,Equiv.apply_symm_apply,dite_eq_right hf,U.endpointMemberZero_row]
  rfl

theorem newEndpointFirstClass_extra_upper_bit (background : U.GlobalBits S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedThreeTowerBit→Bool)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool)
    (hex : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (b : (scheduleNode S r).physicalParent) (x m : ℕ) :
    let c : U.EndpointClass l := (κ,n)
    let j := (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberZero l c)
    let i := (U.endpointExtraPosition S k r hr l hex).symm (b,x,m)
    (background.useWindow gap A).atSite q r h (l,l,i,j)=
      A (PrintedThreeTowerBit.upperEndpoint true l
        (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0)
        (((scheduleNode S r).physicalParentCode b,x),m)) := by
  dsimp only
  rw [background.useWindow_next gap A q r h hq hr,U.nextPhysicalBitName_endpoint]
  simp only [actualEndpointNextOwner,Equiv.apply_symm_apply,dite_eq_left hex,U.endpointMemberZero_row]
  rw [U.endpointExtraPosition_key_member S k r hr l hex,Equiv.apply_symm_apply]
  rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.newEndpointFirstClass_lower_bit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.newEndpointFirstClass_extra_upper_bit
