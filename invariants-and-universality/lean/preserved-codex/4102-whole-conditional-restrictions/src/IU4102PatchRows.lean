import IU4102ShiftTail
import IU4102CrossRows
import IU4102JointSpace
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W z₀ k i j U T U₀ U₁ r m n b c d x y f g h σ τ ρ α β : V}
variable {c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁ : V}
variable {priv₀ priv₁ local₀ local₁ mult : Prop}
variable {part : V → V → Prop}

def AboveDigits (a L W j U : V) : Prop :=
  ∀ r m n d, j ∈ r → rel U r m n → FreeSlot a L W r m d → FreeSlot a L W r n d

def SameFibreRow (w a L W r f : V) : Prop :=
  SlotPermutation w f ∧ ∀ m n, val f m n → Siblings w a L W r m n

structure PatchRespects (c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁ : V) : Prop where
  common : RowRespects f₀ f₁ (SharedIndex c₀ c₁) (SharedIndex c₀ c₁)
  common₀ : RowRespects f₀ f₀ (SharedIndex c₀ c₀) (SharedIndex c₀ c₀)
  common₁ : RowRespects f₁ f₁ (SharedIndex c₁ c₁) (SharedIndex c₁ c₁)
  group₀ : RowRespects g₀ g₀ (InGroup p₀) (InGroup p₀)
  group₁ : RowRespects g₁ g₁ (InGroup p₁) (InGroup p₁)
  members : RowRespects g₀ g₁ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀ p₁ q₀ q₁)
  members₀ : RowRespects g₀ g₀ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀ p₀ q₀ q₀)
  members₁ : RowRespects g₁ g₁ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁ p₁ q₁ q₁)
  extra₀ : RowRespects h₀ h₀ (InGroup e₀) (InGroup e₀)
  extra₁ : RowRespects h₁ h₁ (InGroup e₁) (InGroup e₁)

structure ActiveRows (a L W k i j U f g h : V) : Prop where
  first : ∀ m n, rel U k m n → val f m n
  second : ∀ m n, rel U i m n → val g m n
  third : ∀ m n, rel U j m n → val h m n
  above : AboveDigits a L W j U

theorem ActiveRows.read (per : TreeAction w a L W U) (ra : r ∈ a)
    (pf : SlotPermutation w f) (law : ∀ m n, rel U r m n → val f m n) :
    ∀ m n, rel U r m n ↔ val f m n := by
  intro m n
  refine ⟨law m n,fun mn => ?_⟩
  obtain ⟨b,mb⟩ := per.defined ra (typed pf.1 mn).1
  exact unique pf.1 (law m b mb) mn ▸ mb

theorem identityRow (H : ZF V) (w : V) :
    ∃ f, SlotPermutation w f ∧ ∀ m n, val f m n → m = n := by
  obtain ⟨f,gf,eq⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ h' => h')
  have fixed : ∀ m n, val f m n → m = n := fun m n mn => ((eq m n).mp mn).2.symm
  exact ⟨f,⟨gf,fun m n l ml nl => (fixed _ _ ml).trans (fixed _ _ nl).symm,
    fun m mw => ⟨m,(eq m m).mpr ⟨mw,rfl⟩⟩⟩,fixed⟩

theorem TreeAction.patchRows (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (per : TreeAction w a L W T)
    (one : FitsBank w a L W k T f)
    (two : FitsBank w a L W i T g)
    (three : FitsBank w a L W j T h) :
    ∃ U, TreeAction w a L W U ∧ BankBelow U T k ∧ ActiveRows a L W k i j U f g h := by
  obtain ⟨l,jl⟩ := adjunction H j j
  have hl := succOrd (succOrd (succOrd (ordMember trees.height ka) ki) ij) jl
  have il := (jl i).mpr (.inl (succMem ij))
  have kl := hl.1 _ il _ (succMem ki)
  obtain ⟨S,ps,good,low,left,mid,right⟩ := per.patchThree H trees zz tr ki ij jl ka one two three
  obtain ⟨id,pid,fixed⟩ := identityRow H w
  obtain ⟨U,pt,pre,late⟩ := ps.shiftTail H trees hl good pid
  refine ⟨U,pt,fun r rk m n => (pre _ (hl.1 _ kl _ rk) m n).trans (low _ rk m n),
    fun m n e => left _ _ ((pre _ kl m n).mp e),
    fun m n e => mid _ _ ((pre _ il m n).mp e),
    fun m n e => right _ _ ((pre _ (succMem jl) m n).mp e),?_⟩
  intro r m n d jr mn md
  have off : r ∉ l := fun rl =>
    ((jl r).mp rl).elim (asymm H jr) (fun eq => noSelfMem H _ (eq ▸ jr))
  obtain ⟨e,_,ne⟩ := trees.digit (i:=r) (pt.types mn).2.2
  exact (fixed _ _ (late r m n d e off mn md ne)).symm ▸ ne

theorem RowRespects.patch (row' : RowRespects σ τ part part)
    (one : ∀ m n, rel U₀ r m n → val σ m n) (two : ∀ m n, rel U₁ r m n → val τ m n) :
    Respects r U₀ U₁ part :=
  fun m n x y mn xy => row' m n x y (one m n mn) (two x y xy)

theorem PatchRespects.joint (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (per : TreeAction w a L W T)
    (a₀ : FitsBank w a L W k T f₀) (a₁ : FitsBank w a L W k T f₁)
    (b₀ : FitsBank w a L W i T g₀) (b₁ : FitsBank w a L W i T g₁)
    (d₀ : FitsBank w a L W j T h₀) (d₁ : FitsBank w a L W j T h₁)
    (ok : PatchRespects c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁) :
    ∃ U₀ U₁, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ ∧
      BankBelow U₀ T k ∧ BankBelow U₁ T k ∧
      ActiveRows a L W k i j U₀ f₀ g₀ h₀ ∧ ActiveRows a L W k i j U₁ f₁ g₁ h₁ := by
  obtain ⟨U₀,u,pre,one⟩ := per.patchRows H trees zz tr ki ij ka a₀ b₀ d₀
  obtain ⟨U₁,v,pre',two⟩ := per.patchRows H trees zz tr ki ij ka a₁ b₁ d₁
  exact ⟨U₀,U₁,⟨u,v,fun r rk m n => (pre r rk m n).trans (pre' r rk m n).symm,
    ok.common.patch one.first two.first,ok.common₀.patch one.first one.first,
    ok.common₁.patch two.first two.first,ok.group₀.patch one.second one.second,
    ok.group₁.patch two.second two.second,ok.members.patch one.second two.second,
    ok.members₀.patch one.second one.second,ok.members₁.patch two.second two.second,
    ok.extra₀.patch one.third one.third,ok.extra₁.patch two.third two.third⟩,pre,pre',one,two⟩

theorem SameFibreRow.fits (row' : SameFibreRow w a L W r σ)
    (fixed : ∀ r m n, rel T r m n → m = n) : FitsBank w a L W r T σ :=
  fun _ => ⟨row'.1,fun m n x mn mx => fixed r m x mx ▸ row'.2 m n mn⟩

def FixedBelow (k U : V) : Prop := ∀ r m n, r ∈ k → rel U r m n → m = n

/-- Arbitrary permutations within each fibre at the three active ranks,
with fixed slots below and unchanged free digits above. -/
theorem jointRows (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (a₀ : SameFibreRow w a L W k f₀) (a₁ : SameFibreRow w a L W k f₁)
    (b₀ : SameFibreRow w a L W i g₀) (b₁ : SameFibreRow w a L W i g₁)
    (d₀ : SameFibreRow w a L W j h₀) (d₁ : SameFibreRow w a L W j h₁)
    (ok : PatchRespects c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁) :
    ∃ U₀ U₁, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ ∧
      FixedBelow k U₀ ∧ FixedBelow k U₁ ∧
      ActiveRows a L W k i j U₀ f₀ g₀ h₀ ∧ ActiveRows a L W k i j U₁ f₁ g₁ h₁ := by
  obtain ⟨T,per,fixed⟩ := identityAction H w a L W
  obtain ⟨U₀,U₁,pair',low,low',rows⟩ := ok.joint H trees zz tr ki ij ka per
    (a₀.fits fixed) (a₁.fits fixed) (b₀.fits fixed) (b₁.fits fixed)
    (d₀.fits fixed) (d₁.fits fixed)
  exact ⟨U₀,U₁,pair',fun r m n rk mn => fixed _ _ _ ((low _ rk _ _).mp mn),
    fun r m n rk mn => fixed _ _ _ ((low' _ rk _ _).mp mn),rows⟩

#print axioms TreeAction.patchRows
#print axioms PatchRespects.joint
#print axioms jointRows
end IU4102.Native
