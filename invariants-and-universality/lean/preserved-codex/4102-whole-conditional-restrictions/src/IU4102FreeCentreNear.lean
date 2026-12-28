import IU4102FreeCentre
import IU4102FreshClass
import IU4102JointCylinderBoundary
import IU4102LockDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B T Y D' T' m n u I z o e N b d : V}
variable {priv₀ local₀ local₂ : Prop}

def LinkSquare (i b A B : V) : Prop :=
  ∀ m n, m ∈ b → n ∈ b → (LinkBit A i m n ↔ LinkBit B i m n)

theorem linkSquareControl (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (bw : b ∈ w) :
    ∃ l, l ∈ w ∧ ∀ A B, RawAddressData w a A → RawAddressData w a B →
      Near w I z o N l A B → LinkSquare i b A B := by
  obtain ⟨l,lw,bound⟩ := bandBound H hw num bank i i bw bw
  refine ⟨l,lw,?_⟩
  intro A B ra rb near m n mb nb
  obtain ⟨q,pos⟩ := bank.position H hw num ia ((omegaOrd H hw).1 _ bw _ mb)
    ((omegaOrd H hw).1 _ bw _ nb)
  exact near.keepsLink ra rb bank ki (bound m n q mb nb (.inl pos)) pos

/-- A middle slot has a bounded class label. For partnered classes we
read just the transversal in the wing, since its class bits agree.
Only the reverse bounds of the two shared injections are used. -/
theorem centreLinkBound (H : ZF V) (hw : omega w)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (bw : b ∈ w) :
    ∃ l, l ∈ w ∧ sub b l ∧ ∀ D D' T T',
      ClassBits D i c₃ p₂ → ClassBits D' i c₃ p₂ →
      LinkSquare i l D D' → LinkSquare i l T T' →
      ∀ m n, m ∈ b → n ∈ b → Incident c₀ n →
        (WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n ↔ WingBit D' T' i c₃ c₀ p₂ p₀ q₂ q₀ m n) := by
  obtain ⟨f,fi,paired⟩ := wing.classes.transversal H hw wing.sharedClasses
  obtain ⟨h,hw',label⟩ := forwardBound H hw mid.classes.labels bw
  obtain ⟨r,rw,num⟩ := reverseBound H hw mid.sharedClasses.labels mid.sharedClasses.single hw'
  obtain ⟨g,gw,member⟩ := forwardBound H hw fi.1 rw
  obtain ⟨c,cw,index⟩ := reverseBound H hw mid.common.labels mid.common.single bw
  obtain ⟨p,pw,lower⟩ := forwardBound H hw wing.common.labels cw
  obtain ⟨s,sw,bs,hs⟩ := jointLength H hw bw hw'
  obtain ⟨t,tw,gt,pt⟩ := jointLength H hw gw pw
  obtain ⟨l,lw,sl,tl⟩ := jointLength H hw sw tw
  refine ⟨l,lw,fun _ x => sl _ (bs _ x),?_⟩
  intro D D' T T' old new' nearD nearT m n mb nb inc
  obtain ⟨u,mu⟩ := total mid.classes.labels ((omegaOrd H hw).1 _ bw _ mb)
  have uh := label _ _ mb mu
  by_cases used : Incident q₀ u
  · obtain ⟨x,xu⟩ := used
    have xw := (typed mid.sharedClasses.labels xu).1
    obtain ⟨v,xv⟩ := total wing.sharedClasses.labels xw
    obtain ⟨a',xa⟩ := total fi.1 xw
    obtain ⟨y,yn⟩ := inc
    obtain ⟨z,yz⟩ := total wing.common.labels (typed mid.common.labels yn).1
    have sh : SharedIndex c₃ c₀ z n := ⟨y,yz,yn⟩
    have mem : MemberPair p₂ p₀ q₂ q₀ a' m := ⟨v,u,paired _ _ _ xa xv,mu,x,xv,xu⟩
    have al := tl _ (gt _ (member _ _ (num _ _ xu uh) xa))
    have zl := tl _ (pt _ (lower _ _ (index _ _ yn nb) yz))
    exact (WingBit.cross wing mid old mem sh).symm.trans
      ((nearD _ _ al zl).trans (WingBit.cross wing mid new' mem sh))
  exact (WingBit.unpaired wing mid mu inc used).trans
    ((nearT u n (sl _ (hs _ uh)) (sl _ (bs _ nb))).trans
      (WingBit.unpaired wing mid mu inc used).symm)

/-- A single bound works uniformly over both endpoint and background.
Only links in row i need to agree on the two input squares. -/
theorem centreControl (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ ∀ D B T D' T' Y,
      RawAddressData w a B → TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B → FreeCentre i c₀ p₀ q₀ T B →
      ClassBits D' i c₃ p₂ → LinkSquare i l D D' → LinkSquare i l T T' →
      CentrePatch w a i c₃ c₀ p₂ p₀ q₂ q₀ D' T' B Y → Near w I z o N d Y B := by
  obtain ⟨b,bw,bd⟩ := slotBound H hw num bank dw
  obtain ⟨l,lw,_,read⟩ := centreLinkBound H hw wing mid bw
  refine ⟨l,lw,?_⟩
  intro D B T D' T' Y rb pair' free bits nd nt patch
  apply patch.outside.symm.preserveNear ki patch.raw rb
  intro q m n qd pos
  obtain ⟨mb,nb⟩ := bd _ _ _ _ qd pos
  have mw := (pos.extent bank).2.2.1
  by_cases inc : Incident c₀ n
  · exact (patch.incident m n mw inc).trans
      ((read D D' T T' pair'.2.2.1 bits nd nt m n mb nb inc).symm.trans
        (free.pins wing mid pair' mw inc).symm)
  exact patch.other m n inc

/-- The same bound on physical positions in both input diagrams
suffices to obtain the new middle diagram in the requested cylinder. -/
theorem PairSide.controlFreeCentre (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ ∀ D D' T T' B,
      RawAddressData w a D → RawAddressData w a D' →
      RawAddressData w a T → RawAddressData w a T' → RawAddressData w a B →
      TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B → FreeCentre i c₀ p₀ q₀ T B →
      ClassBits D' i c₃ p₂ → Near w I z o N l D D' → Near w I z o N l T T' →
      ∃ Y, CentrePatch w a i c₃ c₀ p₂ p₀ q₂ q₀ D' T' B Y ∧ Near w I z o N d Y B := by
  obtain ⟨b,bw,control⟩ := centreControl H hw num bank ki wing mid dw
  obtain ⟨l,lw,square⟩ := linkSquareControl H hw num bank ki ia bw
  refine ⟨l,lw,?_⟩
  intro D D' T T' B rd rd' rt rt' rb pair' free bits nd nt
  obtain ⟨Y,patch⟩ := patchCentre H ki ia wing mid rb bits T'
  exact ⟨Y,patch,control D B T D' T' Y rb pair' free bits
    (square _ _ rd rd' nd) (square _ _ rt rt' nt) patch⟩

#print axioms PairSide.controlFreeCentre
#print axioms linkSquareControl
#print axioms centreLinkBound
#print axioms centreControl
end IU4102.Native
