import IU4102RawPlacedEvaluation
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Project a pre-existing paired run without replacing any evaluation bank.
This is the nominal interface for binding placement to an already constructed
space of all raw diagrams on the very same physical layout. -/
theorem pairedRunOnExistingBanks (H : ZF V)
    {w a L W C E A G K M P Base Sym Paths T : V}
    (ha : ord a) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (t : RecGraph placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a T) :
    ∃ D J, PlaceProjection true T a D ∧ PlaceProjection false T a J ∧
      RawAddressData w a D ∧ RawEvaluation w C a L W A G K M P D J := by
  have run (i p : V) (ia : i ∈ a) (ip : val T i p) : ∃ S R d f,
      past T i S ∧ PlaceProjection false S i R ∧ pair p d f ∧ RankedRoster w C i f ∧
      CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R d f := by
    obtain ⟨S,ps,st⟩ := t.2 i p ia ip
    obtain ⟨R,d,f,pr,pp,rf,c⟩ :=
      (placementProgramRead w a L W C E A G K M P Base Sym Paths i S p).mp st
    exact ⟨S,R,d,f,ps,pr,pp,rf,c⟩
  have pairs (i p : V) (ip : val T i p) : ∃ d f, pair p d f := by
    obtain ⟨_,_,d,f,_,_,pp,_⟩ := run i p (typed t.1 ip).1 ip
    exact ⟨d,f,pp⟩
  obtain ⟨D,pD⟩ := placeProjectionExists H true t.1 pairs
  obtain ⟨J,pJ⟩ := placeProjectionExists H false t.1 pairs
  have rawTypes (i d : V) (vd : val D i d) :
      (void i → graph d (el w) (fun x => graph x (el w) Bits)) ∧
      (∀ j, succ j i → graph d (el w) (fun S => sub S w)) ∧
      (lim i → graph d (el w) (fun p => maps p w w)) := by
    obtain ⟨ia,p,d',_,ip,pp,e⟩ := (pD.2 i d).mp vd
    obtain ⟨_,_,d'',_,_,_,pp',_,cv⟩ := run i p ia ip
    have eq : d = d'' := e.trans (pairInj pp pp').1
    exact eq.symm ▸ causalPayloadTypes logical cv (fun h => noSelfMem H a (h ▸ ia))
  refine ⟨D,J,pD,pJ,
    ⟨pD.1, fun i d vd => (rawTypes i d vd).1,fun i j d vd => (rawTypes i d vd).2.1 j,
      fun i d vd => (rawTypes i d vd).2.2⟩,pJ.1,?_⟩
  intro i f ia vf
  obtain ⟨_,p,_,f',ip,pp,e⟩ := (pJ.2 i f).mp vf
  obtain ⟨S,R,d,f'',ps,rp,pp',rank,cv⟩ := run i p ia ip
  have eq : f = f'' := e.trans (pairInj pp pp').2
  have vd : val D i d := (pD.2 i d).mpr ⟨ia,p,d,f'',ip,pp',rfl⟩
  exact ⟨R,placementProjectionPast H ha pJ ia ps rp,eq.symm ▸ rank,
    eq.symm ▸ causalPlacementAddressStep cv vd⟩

/-- The placed diagram is an actual member of the fixed raw carrier, and
the constructed readout is the entry of its already fixed exact evaluator
bank, not just an evaluation under independently selected anchors. -/
theorem actualPlacementInExistingRawBank (H : ZF V)
    {w a L W C E Q A G K M P Base Sym Paths X B : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (hA : fam A (fun j => le j a)) (tA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tag : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a)) (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (carrier : ∀ D, D ∈ X ↔ RawAddressData w a D)
    (bank : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) :
    ∃ T D J, RecGraph placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a T ∧
      PlaceProjection true T a D ∧ PlaceProjection false T a J ∧ D ∈ X ∧ val B D J := by
  obtain ⟨T,run⟩ := actualPairedAddressRun H hw ha lad tw space word layout logical hA tA hG hK tag hM eM
  obtain ⟨D,J,pD,pJ,raw,ev⟩ := pairedRunOnExistingBanks H ha logical run
  have dx := (carrier D).mpr raw
  exact ⟨T,D,J,run,pD,pJ,dx,(bank D J).mpr ⟨dx,ev⟩⟩

end IU4102.Native
