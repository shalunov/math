import IU4102NativeDenseSplit
import IU4102NativeFixedStrip
import IU4102NativeRigidPrefix
import IU4102JointMoveTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X p I z o N e k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂
  D Y U π r x y t d v u h f g b : V}

/-- Permuting whole labels transports every digit of a cell. At a limit
rank we keep the actual digits, including nonzero values. -/
theorem DigitMotion.carriesAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (digits : DigitMotion w I z o π r) (read : ReadCoordinates w r x y)
    (tw : t ∈ w) (dw : d ∈ w) (td : val π t d)
    (cell : TrialCell w I z o x k d v) : TrialCell w I z o y k t v := by
  have eq (n : V) (nw : n ∈ w) (b : V) :
      TrialDigit w I z o x d n b ↔ TrialDigit w I z o y t n b := by
    obtain ⟨i,iw,ei⟩ := firstNumber H hw num tw nw
    obtain ⟨j,_,ej⟩ := firstNumber H hw num dw nw
    have ij := (digits.2 i j).mpr ⟨iw,.inl ⟨t,n,d,(ei _).mpr rfl,td,(ej _).mpr rfl⟩⟩
    constructor
    · rintro ⟨l,dl,lb⟩
      cases (ej l).mp dl
      exact ⟨i,(ei _).mpr rfl,(read.2 _ _ ij _).mpr lb⟩
    rintro ⟨l,tl,lb⟩
    cases (ei l).mp tl
    exact ⟨j,(ej _).mpr rfl,(read.2 _ _ ij _).mp lb⟩
  rcases cell with ⟨zk,real'⟩ | ⟨sk,mask⟩ | ⟨lk,stream⟩
  · exact digits.carries H hw num read zk tw dw td (.inl ⟨zk,real'⟩)
  · refine .inr (.inl ⟨sk,fun n => (mask n).trans (and_congr_right fun nw => ?_)⟩)
    exact exists_congr fun b => and_congr_left' (eq n nw b)
  exact .inr (.inr ⟨lk,stream.1,fun n b => (stream.2 n b).trans (and_congr_right fun nw => eq n nw b)⟩)

theorem LabelRead.movedAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (fixed : FixesBelow U k) (ka : k ∈ a) (gh : maps h w w)
    (labels : LabelRead w I z o k h D x)
    (move : DiagramMove w a L W U D Y)
    (digits : DigitMotion w I z o π r) (read : ReadCoordinates w r x y)
    (shift : ∀ n t d, n ∈ b → val h n t → Shifted k U h t d → val π t d) :
    ∀ n t v, n ∈ b → val h n t → rel Y k n v → TrialCell w I z o y k t v := by
  intro n t v nb nt nv
  obtain ⟨m,mn⟩ := move.per.ontoAt ka (typed gh nt).1
  obtain ⟨d,md⟩ := total gh (move.per.types mn).2.1
  obtain ⟨u,mu⟩ := move.source.cellAt ka (move.per.types mn).2.1
  cases move.target.cellUnique (move.cellUnchangedOfLowerFixed H trees fixed mn mu) nv
  exact digits.carriesAtSplit H hw num read (typed gh nt).2 (typed gh md).2
    (shift _ _ _ nb nt ⟨m,n,mn,nt,md⟩) (labels _ _ _ md mu)

/-- The joint actions agree below k. Requiring the second to be the
identity there therefore fixes the lower coordinates on both sides. -/
def FixedActionSections (w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ : V) : Prop :=
  ∀ U₀ U Y₀ Y s d b, JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U →
    FixesBelow U k → DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U D₂ Y →
    val V₀ s Y₀ → val V₁ s Y → d ∈ w → b ∈ w →
    ∃ r Z₀ Z, maps r w w ∧ SameWord s r d ∧ Passes w T r ∧ val V₀ r Z₀ ∧ val V₁ r Z ∧
      KeepsCells k b Y₀ Z₀ ∧ KeepsCells k b Y Z

theorem MovingSections.allActionsAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (wing : LabelRead w I z o k h D₀ x) (centre : LabelRead w I z o k f D₂ x)
    (sections : MovingSections w I z o k h f V₀ V₁ T x) :
    FixedActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ := by
  have hw := trees.nats
  intro U₀ U Y₀ Y s d b banks fixed left right' sy₀ sy dw bw
  have fixed₀ : FixesBelow U₀ k := fun j m n jk mn =>
    fixed j m n jk ((banks.prefixBank j jk m n).mp mn)
  obtain ⟨l,lw,all'⟩ := slotBound H hw num bank dw
  obtain ⟨c,cw,lc,bc⟩ := jointLength H hw lw bw
  obtain ⟨π,per,lsh,rsh⟩ := banks.bothMoves H hw gh gf fi fg cw
  obtain ⟨y,r,dig,read,yes⟩ := sections _ per
  obtain ⟨yl,yr,seed⟩ := (full.exactRange _ _).mp ⟨s,sy₀,sy⟩
  obtain ⟨A,sp₀⟩ := splitChart H hw num chart.space yl k gh.labels
  obtain ⟨C,sp⟩ := splitChart H hw num chart.space yr k gf
  obtain ⟨Y₁,yy₁⟩ := total sp₀.chart read.1
  obtain ⟨Y₂,yy₂⟩ := total sp.chart read.1
  have all'' : ∀ j i m n, j ∈ d → CellPosition w I z o N j i m n → m ∈ c ∧ n ∈ c :=
    fun _ _ _ _ jd pos => ⟨lc _ (all' _ _ _ _ jd pos).1,lc _ (all' _ _ _ _ jd pos).2⟩
  obtain ⟨marks₀,near₀⟩ := sp₀.fixedBlock H hw ka chart yy₁ cw
    (wing.movedAtSplit H hw num trees fixed₀ ka gh.labels left dig read lsh) all''
  obtain ⟨marks,near⟩ := sp.fixedBlock H hw ka chart yy₂ cw
    (centre.movedAtSplit H hw num trees fixed ka gf right' dig read rsh) all''
  have pair' := sp₀.typedPair H ka ki ij sp mid gh seed yy₁ yy₂
  have in₀ := (typed sp₀.chart yy₁).2
  have in₁ := (typed sp.chart yy₂).2
  obtain ⟨t,_,st,ty₁,ty₂⟩ := full.reopen _ _ _ _ _ _ sy₀ sy in₀ in₁ pair' dw near₀ near
  have den := yes.denseAtSplit H hw num chart full ka gh.labels gf in₀ in₁ read.1
    (sp₀.produces ka yy₁) (sp.produces ka yy₂)
  obtain ⟨q,Z₀,Z,gq,tq,pass,qz₀,qz,eq₀,eq⟩ :=
    den _ _ _ _ ty₁ ty₂ (fun _ => Iff.rfl) (fun _ => Iff.rfl) dw
  exact ⟨q,Z₀,Z,gq,st.trans tq,pass,qz₀,qz,marks₀.weaken bc eq₀,marks.weaken bc eq⟩

theorem OpenTypedChart.moveTestsAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (tests : RealTests w T) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      FullSection w I z o k h f V₀ V₁ T x ∧
      ∀ D₀ D₂, LabelRead w I z o k h D₀ x → LabelRead w I z o k f D₂ x →
        FixedActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ := by
  have hw := trees.nats
  obtain ⟨S,gs,sec'⟩ := full.fullSectionsAtSplit H hw num bank ad chart ka prod ki ij mid
    gh gf fi fg tests
  obtain ⟨R,gr,move⟩ := orbitTests H hw num ad gs
  obtain ⟨A,ga,both'⟩ := intersectTests H hw gs gr
  refine ⟨A,ga,?_⟩
  intro x gx xa
  obtain ⟨xs,xr⟩ := (both' _).mp xa
  have stable : MovingSections w I z o k h f V₀ V₁ T x := by
    intro π finite
    obtain ⟨y,r,dig,read,pass⟩ := move x gx xr π finite
    exact ⟨y,r,dig,read,sec' y read.1 pass⟩
  exact ⟨sec' x gx xs,fun _ _ wing centre => stable.allActionsAtSplit H trees num bank chart full ka
    ki ij mid gh gf fi fg wing centre⟩

#print axioms DigitMotion.carriesAtSplit
#print axioms LabelRead.movedAtSplit
#print axioms MovingSections.allActionsAtSplit
#print axioms OpenTypedChart.moveTestsAtSplit
end IU4102.Native
