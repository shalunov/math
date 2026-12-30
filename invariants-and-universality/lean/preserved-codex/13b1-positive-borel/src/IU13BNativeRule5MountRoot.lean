import IU13BNativeRule5MountEvidence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {d : Book V}
variable {δ W θ Tower Tree T Clock K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
  Marks Lang Raw Names F PP Par Var EncName namedδ rankX Bound Pairs Real : V.obj}

def Root (V : ZFCModel.{0}) (b : GStarAtoms V) (d : Book V)
    (δ W θ Tower Tree T K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload Marks
      Raw Names F PP Par Var EncName namedδ rankX : V.obj) : Prop :=
  V.mem Tree (V.app Tower νL) →
  ∀ hist, V.mem hist d.H →
  ∃ g, V.Map g V.omega (V.app Tower (V.succ νL)) ∧ V.atPair g V.empty Tree ∧ V.atPair g V.one νL ∧
  ∃ v left right z a₀ p₀ g₀ mark,
    V.mem v (V.app W δ) ∧ v = PackNode V V.empty left right z a₀ p₀ g₀ ∧
    V.mem v T ∧ V.atPair K v V.empty ∧ BitsAt V x V.empty left ∧ BitsAt V y V.empty right ∧
    V.atPair (V.app Sats (V.succ νL)) mark g ∧
    V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree ∧
    ∀ ζ, V.mem ζ δ → ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ V.mem u b.root ∧
      Evidence V b d δ W θ Tower Sats Codes Free Largest Inside Inacc Stretch Payload Marks Raw Names F
        PP Par Var EncName namedδ rankX hist νL g V.empty V.empty V.empty V.empty mark τ u

/-- The same phase graph works for root choices on every history. -/
theorem mounted_root (m : Mounted V b Payload Marks rankX d)
    (law : Rule5.BranchRootLaw V (localAtoms b) δ W θ Tower Tree T K Tower Sats νL x y Codes
      Free Largest Inside Inacc Stretch Payload Marks Raw Names F PP Par Var EncName namedδ)
    (xd : V.mem rankX δ) :
    Root V b d δ W θ Tower Tree T K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
      Marks Raw Names F PP Par Var EncName namedδ rankX := by
  intro treeLower hist hh
  obtain ⟨_,_,sm,xm,_,prev,_,_⟩ := m.reads _ hh
  obtain ⟨g,gm,treeSlot,nuSlot,v,lb,rb,z,a₀,p₀,g₀,vd,eq,vt,tk,bl,brt,
    Moves,Packets,Ranked,mark,mv,ps,rk,marked,markFree,nodeRead,node,A,phase,_,_,_,_,
    a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,_,_,cutA,priorA,_,_,_,upperTruth,_,_,_,_,_,_,small,
    _,lowTruth,_,_,_,_,select⟩ := law d.PrevT d.LensT d.WordsT d.SubtypesT d.InputsT
      d.H d.Length d.Prev d.Lens d.Words d.Subtypes d.Inputs rankX hist _ _ _ _ _ _
      m.len m.prev m.lens m.words m.subtypes m.inputs hh
      (m.len.2 _ hh).2 (m.prev.2 _ hh).2 (m.lens.2 _ hh).2 (m.words.2 _ hh).2
      (m.subtypes.2 _ hh).2 (m.inputs.2 _ hh).2 (m.len.2 _ hh).1 xm sm prev treeLower xd
  obtain ⟨em,ep,er,ea⟩ := m.identify mv ps rk phase
  subst Moves Packets Ranked A
  refine ⟨g,gm,treeSlot,nuSlot,v,lb,rb,z,a₀,p₀,g₀,mark,vd,eq,vt,tk,bl,brt,nodeRead.mpr node,node,?_⟩
  intro ζ zd
  obtain ⟨τ,u,zt,td,ht,strong,_,lowerδ,minus,graph,ut,ud,ua,ue,cut,short,role,_,stock,_,
    mc,nodeHit,stretch,tests,el,edge⟩ := select ζ zd
  have present := (cut mark).mpr ⟨(upperTruth _ td _).mpr ⟨mc,nodeRead.mpr node⟩,markFree⟩
  have emp (Y : V.obj) : V.Map V.empty V.empty Y :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  have typed := m.typed hh (emp V.omega) (emp b.X) (fun _ h => (V.laws.empty_spec _ h).elim) stock edge
  exact ⟨τ,u,zt,td,ht,role,ut,ud,ua,ue,marked,present,nodeHit,el,stock,edge,
    typed,a,Lq,Bq,Lower,Signed,cutA,priorA,small τ td,lowTruth τ td,lowerδ,short,minus,
    stretch,tests,strong,graph⟩

end IU13B1.NativeGstar.Rule5Mount
