import IU4102LockedFuse
import IU4102LockedRows
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

/-- In the section keeping the wing through its last constrained row
and the middle public bits fixed, require density only at the current
transported split labels. Keep a finite number of whole payloads. -/
def LockedSections (w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ U Y s A B d b n,
    JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U →
    DiagramMove w a L W U D₂ Y → val V₀ s A → val V₁ s B →
    RawBelow D₀ A l → RawBelow Y B j → d ∈ w → b ∈ w → n ∈ w →
    ∃ r A' B', SameWord s r d ∧ row D n r ∧ val V₀ r A' ∧ val V₁ r B' ∧
      RawBelow D₀ A' l ∧ LockedRows k i c₀ D₂ B' ∧ KeepsCells k b Y B'

set_option maxHeartbeats 2500000 in
theorem LockedSections.step (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j)
    (jl : succ j l) (ia : i ∈ a)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (dx : D₀ ∈ X) (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀) (diag : IdentityLabels w h)
    (alt' : PairSide w a L W k i j c₀ p₀ h e₀ True False)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (tests : RealTests w D)
    (live : LockedSections w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂) :
    LockedStep w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂ := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  have ja := succLt H ha ij ia
  have hj := succOrd (ordMember ha ia) ij
  have hl := succOrd hj jl
  have kj := hj.1 _ (succMem ij) _ (succMem ki)
  have stable := full.unequal hl (hl.1 _ (succMem jl) _ kj) (hl.1 _ (succMem jl) _ (succMem ij))
    (succMem jl) hj kj (succMem ij) (mid.extra.unique (fun e => e.1 trivial))
  have self {Y : V} (raw : RawAddressData w a Y) (d : V) : Near w I z o N d Y Y := by
    intro _ _ _ _ _ _ _ _ m n
    cases raw.cellUnique m n
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  intro S U Y s A B d n marks joint mv sa sb lo low dw nw
  obtain ⟨b,c,bw,cw,patch⟩ := marks.privatePatch H trees num bank chart ki ij ia mv c₀
  obtain ⟨m,mw,bm,dm⟩ := jointLength H hw bw dw
  obtain ⟨r,A',B',sr,⟨E,ne,re⟩,ra,rb,lo',lock,keep⟩ :=
    live _ _ _ _ _ _ _ _ joint mv sa sb lo low mw cw nw
  have byx := (typed full.graphs.2 rb).2
  have yx := (chart.space _).mpr mv.target
  have close := (full.keep _ _ _ _ _ _ _ sa sb ra rb bw (sr.cut bm)).2
  obtain ⟨C,cx,bc,yc⟩ := chart.highSplice H ha ja byx yx
  have near := chart.hybridNear H bank yx cx (fun r' rj f => (low r' rj f).symm)
    (fun _ _ _ _ => Iff.rfl) bc yc close (self mv.target b)
  obtain ⟨T,rt,kt,it,go⟩ := patch C cx near (fun n x nc nx =>
    (relReplace (bc k kj) _ _).mp (keep _ _ nc nx))
  obtain ⟨d',w',stay⟩ := (typed tests ne).2.2.1 _ re
  obtain ⟨g,gw,dg,wg⟩ := jointLength H hw dw w'
  obtain ⟨b',bw',bound⟩ := slotBound H hw num bank gw
  obtain ⟨fit,upper⟩ := go b' bw'
  obtain ⟨S',R,Y',gr,joint',mv',rect,_⟩ :=
    fit.rectangle H trees zz tr ki ij ia alt' test joint away trial marks mv rt bw' bw' upper
  have locked := joint'.lockedRows H trees chart ka ki ij ia wing mid fixed diag seed mv'
  have y'x := (chart.space _).mpr mv'.target
  obtain ⟨Z,zx,bz,tz⟩ := chart.highSplice H ha ja y'x byx
  have read := rect.privateWindow (Z := B') (fun f => (bc _ kj f).trans (kt f))
    (fun f => (bc _ (succMem ij) f).trans (it f))
  have close' := locked.near bank chart ki ij y'x byx zx lock bound read bz tz
  have trueJoint := (joint'.locked wing mid fixed diag).2.2.2
  have orig := identityActualDiagram H trees joint.left fixed ((chart.space _).mp dx)
  have ty := trueJoint.transport H trees ka ki ij wing mid orig mv' seed
  obtain ⟨t,td,ty'⟩ := (full.exactRange _ _).mpr ⟨dx,y'x,ty⟩
  obtain ⟨v',va,vz⟩ := stable.extend t _ _ _ _ td ty' (typed full.graphs.1 ra).2 zx lo' bz
  obtain ⟨q,_,rq,qa,qz⟩ := stable.reopen _ _ _ _ _ _ _ ra rb va vz gw
    (self ((chart.space _).mp (typed full.graphs.1 ra).2) _) close'.symm
  exact ⟨S',R,Y',q,A',Z,g,gr,joint',mv',qa,qz,lo',bz,(sr.cut dm).trans (rq.cut dg),
    gw,fun y gy eq => ⟨E,ne,stay _ gy ((rq.trans eq).cut wg)⟩⟩

#print axioms LockedSections.step
end IU4102.Native
