import IU4102NativeFixedStrip
import IU4102JointBanks
import IU4102IncidentBits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U h t n : V}
variable {priv₀ local₀ local₂ : Prop}

def Stationary (U : V) : Prop := ∀ r m n, rel U r m n → m = n

def IdentityLabels (w h : V) : Prop := ∀ m n, val h m n ↔ m ∈ w ∧ m = n

/-- Use the internal diagonal graph for every shared class label.
The actual middle classes and the extra labels are unchanged. -/
theorem PairSide.dummy (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) :
    ∃ h, IdentityLabels w h ∧ PairSide w a L W k i j c₀ p₀ h e₀ True False := by
  obtain ⟨h,gh,read⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ e => e)
  have eq : IdentityLabels w h := fun m n => (read m n).trans (and_congr Iff.rfl eq_comm)
  obtain ⟨_,_,rich⟩ := trees.richRosters H ad i
  have same : SharedLabels w a L W i h False := by
    refine ⟨gh,fun m n b mb nb => ((eq m b).mp mb).2.trans ((eq n b).mp nb).2.symm,
      ?_,?_,fun _ m mw => ⟨m,(eq m m).mpr ⟨mw,rfl⟩⟩,fun bad => bad.elim⟩
    · intro m n mn
      cases ((eq m n).mp mn).2
      exact Siblings.refl
    intro m mw
    obtain ⟨f,gf,fi⟩ := rich.all m mw
    refine ⟨f,retype gf ?_,fi⟩
    intro r b rb
    have ok := (typed gf rb).2
    exact ⟨ok,b,(eq b b).mpr ⟨ok.1,rfl⟩⟩
  exact ⟨h,eq,mid.common,mid.classes,same,mid.extra.labels,mid.extra.covers,mid.extra.parent,
    fun _ => mid.extra.unique (fun e => e.1 trivial),fun bad => bad.2.elim⟩

theorem Stationary.respects (fixed : Stationary U₀) (r : V) (part : V → V → Prop) :
    Respects r U₀ U₀ part := by
  intro m n x y mn xy
  cases fixed _ _ _ mn
  cases fixed _ _ _ xy
  exact Iff.rfl

theorem JointBanks.lockBelow (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U) :
    FixesBelow U k :=
  fun r m n rk mn => fixed r m n ((joint.prefixBank _ rk m n).mpr mn)

theorem JointBanks.lockIncident
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (inc : Incident c₀ t) (tn : rel U k t n) : t = n := by
  obtain ⟨r,rt⟩ := inc
  obtain ⟨b,rb⟩ := total wing.common.labels (typed mid.common.labels rt).1
  obtain ⟨b',bb⟩ := joint.left.defined (joint.right.types tn).1 (typed wing.common.labels rb).2
  cases fixed _ _ _ bb
  obtain ⟨s,sb,sn⟩ := (joint.common _ _ _ _ bb tn).mp ⟨r,rb,rt⟩
  cases wing.common.single _ _ _ rb sb
  exact unique mid.common.labels rt sn

theorem JointBanks.lockGroup
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀) (diag : IdentityLabels w h)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (tn : rel U i t n) : InGroup p₀ t n := by
  obtain ⟨ia,tw,_⟩ := joint.right.types tn
  obtain ⟨b,tb⟩ := total mid.classes.labels tw
  have bw := (typed mid.classes.labels tb).2
  obtain ⟨b',bb⟩ := joint.left.defined ia bw
  cases fixed _ _ _ bb
  have idb := (diag b b).mpr ⟨bw,rfl⟩
  obtain ⟨x,y,bx,ny,r,rx,ry⟩ := (joint.members _ _ _ _ bb tn).mp ⟨b,b,idb,tb,b,idb,idb⟩
  have by' : b = y := ((diag b x).mp bx).2.trans
    (((diag r x).mp rx).2.symm.trans ((diag r y).mp ry).2)
  exact ⟨b,tb,by'.symm ▸ ny⟩

/-- The dummy member constraint forces the actual middle class of
every slot to stay fixed. It therefore respects the genuine class
pairing on both sides of the original chart. -/
theorem JointBanks.locked
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀) (diag : IdentityLabels w h)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U) :
    FixesBelow U k ∧ (∀ t n, Incident c₀ t → rel U k t n → t = n) ∧
    (∀ t n, rel U i t n → InGroup p₀ t n) ∧
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U := by
  have same {x y : V} (xy : rel U i x y) (b : V) : val p₀ x b ↔ val p₀ y b := by
    obtain ⟨c,xc,yc⟩ := joint.lockGroup mid fixed diag xy
    exact ⟨fun xb => unique mid.classes.labels xc xb ▸ yc,
      fun yb => unique mid.classes.labels yc yb ▸ xc⟩
  refine ⟨joint.lockBelow fixed,fun _ _ => joint.lockIncident wing mid fixed,
    fun _ _ => joint.lockGroup mid fixed diag,joint.left,joint.right,joint.prefixBank,
    joint.common,joint.common₀,joint.common₁,fixed.respects _ _,joint.group₁,?_,
    fixed.respects _ _,?_,joint.extra₀,joint.extra₁⟩
  · intro m n r b mn rb
    cases fixed _ _ _ mn
    simp only [MemberPair,same rb]
  intro m n r b mn rb
  simp only [MemberPair,same mn,same rb]

#print axioms PairSide.dummy
#print axioms Stationary.respects
#print axioms JointBanks.lockBelow
#print axioms JointBanks.lockIncident
#print axioms JointBanks.lockGroup
#print axioms JointBanks.locked
end IU4102.Native
