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

def Move (V : ZFCModel.{0}) (b : GStarAtoms V) (d : Book V)
    (δ W θ Tower Tree T Clock K Sats x y Codes Free Largest Inside Inacc Stretch Payload Marks
      Real Raw Names F PP Par Var EncName namedδ rankX : V.obj) : Prop :=
  ∀ n p raw branch l m β args f Γ, ∀ r : GStarRound V,
    V.mem n V.omega → V.Map p n d.Packets →
    V.Map raw V.omega V.two →
    (∀ j, V.mem j n → ∀ a : GStarRound V, V.app p j = packet a → a.x = V.app raw j) →
    (∀ j, V.mem j V.omega →
      (V.app raw (V.app Clock j) = V.one ↔ V.mem j x) ∧
      (V.app raw (V.succ (V.app Clock j)) = V.one ↔ V.mem j y)) →
    V.mem l n → V.app p l = packet r → GStarI b r →
    V.Map branch V.omega V.omega → V.sub r.t branch →
    V.mem m V.omega → V.succ r.k = V.app Clock m → V.sub (V.succ r.k) n →
    V.mem δ β → V.Map f (V.succ r.k) Γ →
    V.atPair Real r.w (V.ordered (V.succ (V.succ (V.succ β))) args) →
    NativeRule6Tuple V Tree f r.k β args →
    V.mem Tree (V.app Tower β) →
    (∀ j, V.mem j (V.succ r.k) → V.mem (V.ordered j (V.app f j)) (V.app Tower β)) →
    let hist := V.ordered n p
    let k := V.succ r.k
    V.mem hist d.H ∧ V.app d.Length hist = n ∧ V.app d.Tape hist = p ∧
    V.app (V.app d.Lens hist) l = r.k ∧ V.app (V.app d.Words hist) l = r.t ∧
    V.app (V.app d.Subtypes hist) l = r.w ∧ V.app (V.app d.Inputs hist) l = r.x ∧
    (n = V.succ l → V.app d.Prev hist = r.u) ∧
    ∃ s t h, V.Map s k V.two ∧ V.sub s (V.app d.Inputs hist) ∧ V.sub s raw ∧
      V.Map t k V.omega ∧ V.sub t branch ∧ V.sub r.t t ∧
      V.Map h V.omega (V.app Tower (V.succ β)) ∧ NativeRule6Tuple V Tree f k β h ∧
    ∃ v left right z a₀ p₀ g₀ mark,
      V.mem v (V.app W δ) ∧ v = PackNode V m left right z a₀ p₀ g₀ ∧
      V.mem v T ∧ V.atPair K v (V.app Clock m) ∧ BitsAt V x m left ∧ BitsAt V y m right ∧
      V.atPair (V.app Sats (V.succ β)) mark h ∧
      V.mem (V.ordered v (V.ordered k t)) Tree ∧
      ∀ ζ, V.mem ζ δ → ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧
        V.atPair b.exceeds u r.w ∧ V.atPair b.arity r.w (V.succ (V.succ r.k)) ∧
        V.atPair b.arity u (V.succ (V.succ (V.succ r.k))) ∧
        Evidence V b d δ W θ Tower Sats Codes Free Largest Inside Inacc Stretch Payload Marks Raw Names F
          PP Par Var EncName namedδ rankX hist β h l k t s mark τ u

/-- The prior realization is read from the stored finite tuple at β+3.
The active prefix is the clock restriction of the very same raw tape.
The shorter old word is extended on the same branch. -/
theorem mounted_move {T₀ : V.obj} (m : Mounted V b Payload Marks rankX d)
    (law : Rule5.BranchMoveLaw V (localAtoms b) δ W θ Tower Tree T Clock K Tower Sats (V.succ θ)
      x y Codes Free Largest Inside Inacc Stretch Payload Marks Lang Raw Names F PP Par Var EncName namedδ)
    (xd : V.mem rankX δ) (clk : GStarBinaryClock V Clock) (alph : b.X = V.two)
    (tower : V.Map Tower (V.succ θ) T₀) (sat : V.Map Sats (V.succ θ) Bound)
    (langs : V.Map Lang b.types (V.power Codes)) (pay : V.Map Payload b.types (V.power Codes))
    (real : V.Rel b.types Pairs Real (NativeRule6RankRealized V V.omega Tower b.arity Lang Payload Sats)) :
    Move V b d δ W θ Tower Tree T Clock K Sats x y Codes Free Largest Inside Inacc Stretch Payload
      Marks Real Raw Names F PP Par Var EncName namedδ rankX := by
  intro n p raw branch l j β args f Γ r nw pm full aligned bits ln read earlier bm oldRead
    jw step kn db fm oldEdge old treeLower pairsLower
  let hist := V.ordered n p
  have rawB : V.Map raw V.omega b.X := by rwa [alph]
  obtain ⟨hh,le,pe,vis⟩ := m.prefix nw pm rawB aligned
  obtain ⟨lm,wm,sm,xm,_,prev,oldWord,rd⟩ := m.reads _ hh
  have lp : V.mem l (V.app d.Length hist) := le.symm ▸ ln
  obtain ⟨ek,et,ew,ex,last⟩ := rd _ lp r (by rw [pe]; exact read)
  have len : V.atPair (V.app d.Lens hist) l r.k := by rw [←ek]; exact (lm.2 _ lp).2
  have ne : V.app d.Length hist ≠ V.empty := fun e => V.laws.empty_spec _ (e ▸ lp)
  have om : V.Map (V.app (V.app d.Words hist) l) r.k V.omega := by rw [←ek]; exact oldWord l lp
  have om' : V.Map r.t r.k V.omega := et ▸ om
  obtain ⟨s,t,ms,sread,tm,tb,visBits⟩ :=
    visible_restrictions clk jw step (le.symm ▸ kn) full (alph ▸ xm) vis bits bm
  have msB : V.Map s (V.succ r.k) b.X := by rwa [alph]
  obtain ⟨g,high,gm,truth,tuple⟩ :=
    old_realization (b:=b) (r:=r) tower sat langs pay real oldEdge old
  obtain ⟨h,hm,new,v,lb,rb,z,a₀,p₀,g₀,vd,eq,vt,tk,bl,brt,
    Moves,Packets,Ranked,mark,mv,ps,rk,marked,markFree,nodeRead,node,A,phase,_,_,_,_,
    a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,_,_,cutA,priorA,_,_,_,upperTruth,_,_,_,_,_,_,small,
    _,lowTruth,_,_,_,_,select⟩ := law d.PrevT d.LensT d.WordsT d.SubtypesT d.InputsT
      d.H d.Length d.Prev d.Lens d.Words d.Subtypes d.Inputs rankX hist
      _ l (V.succ r.k) t s _ _ _ _ _ r.k branch d.WordStock β g f Γ j
      m.len m.prev m.lens m.words m.subtypes m.inputs hh
      (m.len.2 _ hh).2 (m.prev.2 _ hh).2 (m.lens.2 _ hh).2 (m.words.2 _ hh).2
      (m.subtypes.2 _ hh).2 (m.inputs.2 _ hh).2 (m.len.2 _ hh).1
      lm wm sm len rfl om tm bm (by rw [et]; exact oldRead) tb xm msB sread
      (by rw [ew]; exact earlier.2.1) (prev ne) high db gm (by rw [ew]; exact truth)
      fm tuple treeLower pairsLower xd jw step visBits
  obtain ⟨em,ep,er,ea⟩ := m.identify mv ps rk phase
  subst Moves Packets Ranked A
  have nested := nested_typed_raw_prefix bm om' tm oldRead tb
    (fun _ h => (V.mem_succ _ _).mpr (.inl h))
  refine ⟨hh,le,pe,ek,et,ew,ex,fun e => last (le.trans e),s,t,h,ms,sread,
    fun _ e => vis _ (sread _ e),tm,tb,nested,hm,new,v,lb,rb,z,a₀,p₀,g₀,mark,vd,eq,vt,tk,bl,brt,
    nodeRead.mpr node,node,?_⟩
  intro ζ zd
  obtain ⟨τ,u,zt,td,ht,strong,_,lowerδ,minus,graph,ut,ud,ua,ue,cut,short,role,_,stock,_,
    mc,nodeHit,stretch,tests,el,edge⟩ := select ζ zd
  have present := (cut mark).mpr ⟨(upperTruth _ td _).mpr ⟨mc,nodeRead.mpr node⟩,markFree⟩
  have typed := m.typed hh tm msB sread stock edge
  have exceeds : V.atPair b.exceeds u r.w := by rw [←ew]; exact role
  exact ⟨τ,u,zt,td,ht,exceeds,earlier.2.1,ua,ut,ud,ua,ue,marked,present,nodeHit,el,stock,edge,
    typed,a,Lq,Bq,Lower,Signed,cutA,priorA,small τ td,lowTruth τ td,lowerδ,short,minus,
    stretch,tests,strong,graph⟩

end IU13B1.NativeGstar.Rule5Mount
