import IU13BNativeRule5SelectedEdge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The two arguments at the root must be the actual tree and νL.
Read both the universe and its satisfaction table at νL+1. -/
def RootRealized (V : ZFCModel.{0})
    (Ω zero one two Tree νL Rank Sats Lang Arity Payload u : V.obj) : Prop :=
  ∃ ν U S C T g, ν = V.succ νL ∧ V.atPair Rank ν U ∧ V.atPair Sats ν S ∧
    V.atPair Lang u C ∧ V.atPair Payload u T ∧ V.atPair Arity u two ∧
    V.Map g Ω U ∧ V.atPair g zero Tree ∧ V.atPair g one νL ∧
    ∀ p, V.mem p T ↔ V.mem p C ∧ V.atPair S p g

theorem root_registry (V : ZFCModel.{0}) (Tokens Tree νL Rank Sats Lang Arity Payload : V.obj) :
    ∃ Roots, ∀ u, V.mem u Roots ↔ V.mem u Tokens ∧
      RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Arity Payload u := by
  obtain ⟨Roots,row⟩ := V.cut Tokens
    (push V.omega (push V.empty (push V.one (push V.two (push Tree (push νL (push Rank
      (push Sats (push Lang (push Arity (V.env Payload)))))))))))
    (fun s => RootRealized V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)
      (s 9) (s 10) (s 11) (s 0))
    (by unfold RootRealized; sets16410)
  exact ⟨Roots,row⟩

private theorem empty_map (V : ZFCModel.{0}) (X : V.obj) : V.Map V.empty V.empty X :=
  ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩

theorem root_assignment {Tree νL U d : V.obj}
    (tree : V.mem Tree U) (rank : V.mem νL U) (pad : V.mem d U) :
    ∃ g, V.Map g V.omega U ∧ V.atPair g V.empty Tree ∧ V.atPair g V.one νL ∧
      ∀ j, V.mem j V.omega → ¬ V.mem j V.two → V.atPair g j d := by
  obtain ⟨g,gm,read,gp⟩ := native_rule6_assignment_with_padding
    V.laws.infinity.1.1 (empty_map V V.omega) (fun _ h => h) tree
    (fun _ h => (V.laws.empty_spec _ h).elim) rank pad
  exact ⟨g,gm,read.1,read.2.2,gp⟩

/-- Produce the root token by cutting the actual bank. The history must
carry that very packet and its triple must be in the candidate stock.
No root, elastic or edge membership is an input. -/
theorem selected_root_edge
    {H Moves X Tokens Arity Domain Elastic Roots Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Rank Lang Sats E A Region Languages B hist n prev lens words subtypes xs
      τ νL U S g Tree v mark : V.obj}
    (tables : Rule5DcpTables V Tokens δ Codes Domain Arity Payload Free Largest Inside Inacc Stretch Elastic)
    (roots : ∀ u, V.mem u Roots ↔ V.mem u Tokens ∧
      RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Arity Payload u)
    (phase : V.Rel H Moves A (CodedHistoryII V V.omega V.empty X Tokens Arity Domain Elastic
      Roots E Payload Marks Ranked Length Prev Lens Words Subtypes Inputs rankX))
    (am : V.Map Arity Tokens V.omega) (pm : V.Map Payload Tokens (V.power Codes))
    (hh : V.mem hist H)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (xm : V.Map xs n X)
    (rise : (n = V.empty ∧ V.mem rankX τ) ∨
      (n ≠ V.empty ∧ ∃ d, V.atPair Domain prev d ∧ V.mem d τ))
    (rank : V.atPair Rank (V.succ νL) U) (sat : V.atPair Sats (V.succ νL) S)
    (gm : V.Map g V.omega U) (treeSlot : V.atPair g V.empty Tree) (nuSlot : V.atPair g V.one νL)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) Region →
      V.mem (token V d a b) Tokens ∧ V.atPair Domain (token V d a b) d ∧
      V.atPair Arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Tokens (V.power Codes))
    (langs : ∀ u d a, V.mem u Tokens → V.atPair Domain u d → V.atPair Arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ V.mem p (V.app Languages d) ∧ Rule5FreeInPrefix V Free p a)
    (bmBank : V.Map B δ (V.power Codes)) (td : V.mem τ δ)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p (V.app Languages τ) ∧ V.atPair S p g)
    (bound : ∀ b, V.sub b (V.app B τ) → V.mem (token V τ V.one b) Region)
    (available : ∀ b, (∀ p, V.mem p b ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p V.two) →
      V.mem (V.ordered V.empty (V.ordered V.empty (token V τ V.one b))) Moves ∧
      ∃ pkt w x, V.atPair Ranked hist pkt ∧
        RoundFields V pkt n V.empty V.empty V.empty (token V τ V.one b) w x V.empty)
    (marked : V.atPair Marks (V.ordered V.empty V.empty) mark)
    (reg : V.mem mark (V.app Languages τ)) (markFree : Rule5FreeInPrefix V Free mark V.two)
    (nodeRead : V.atPair S mark g ↔ V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree)
    (node : V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree)
    (tests : Rule5Tests V Free V.one (V.app Languages τ) S g Largest Inside Inacc Stretch) :
    ∃ u, u = token V τ V.one (V.app Payload u) ∧ V.mem u Roots ∧ V.mem u Elastic ∧
      V.atPair A hist (V.ordered V.empty (V.ordered V.empty u)) := by
  have onew : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨u,ut,ud,ua,uc,ue,cut,newTruth,lift⟩ :=
    selected_bank_token stockRead pm lmLang langs bmBank td onew truth bound
  obtain ⟨stock,pkt,w,x,rp,frame⟩ := available _ cut
  rw [← ue] at stock frame
  obtain ⟨hp,hb,hi,hs⟩ := tests
  have elastic := (rule5_selected_elastic_iff tables am ut onew ua newTruth).mpr
    ⟨lift _ hp,lift _ hb,lift _ hi,lift _ hs⟩
  have root := (roots u).mpr ⟨ut,_,_,_,_,_,g,rfl,rank,sat,uc,(pm.2 _ ut).2,ua,gm,
    treeSlot,nuSlot,newTruth⟩
  have member := (newTruth mark).mpr
    ⟨(langs _ _ _ ut ud ua mark).mpr ⟨reg,markFree⟩,nodeRead.mpr node⟩
  refine ⟨u,ue,root,elastic,(phase.2 _ _ hh stock).mpr ?_⟩
  exact ⟨pkt,n,V.empty,V.empty,V.empty,u,w,x,V.empty,_,prev,lens,words,subtypes,xs,
    rp,frame,ln,pv,lr,wr,sr,xr,rfl,rfl,nw,V.laws.infinity.1.1,empty_map V V.omega,
    ut,ua,elastic,xm,empty_map V X,fun _ h0 => (V.laws.empty_spec _ h0).elim,
    ⟨_,_,mark,(pm.2 _ ut).2,rfl,marked,member⟩,⟨τ,ud,rise⟩,.inl ⟨rfl,root⟩⟩

end IU13B1.RankClock.Rule5
