import IU4102MovingLock
import IU4102SplitReplaceSpread
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {h' f : V}

/-- A single ordinary test on a typed chart and a split-label tape
suffices. No private middle link, private split datum, or unmentioned
higher row of the typed chart has to agree with the input diagrams. -/
theorem OpenTypedChart.activeTests (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (gf : maps f w w) (fi : inj f) (gh : WingLabels w c₃ c₀ f g h') (fg : ApartRows f g)
    (tests : RealTests w D) :
    ∃ G, RealTests w G ∧ ∀ r s x A B D₀ D₂,
      val u r s → val v r x → val V₀ s A → val V₁ s B → Passes w G r →
      Protected w k i l c₀ D₀ D₂ A B →
      LabelRead w I z o k h' D₀ x → LabelRead w I z o k f D₂ x →
      D₀ ∈ X → D₂ ∈ X → TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂ →
      ∀ c₂ p₁ p₃ q₃ q₁, ApartRows c₀ c₂ → PartTrials w a L W k i D₂ (Incident c₂) →
      MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂ →
      TwoMeetsBelow w a L W l j V₀ V₁ D D₀ D₂ := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  obtain ⟨T,tt,sec'⟩ := full.frozenSections H hw ha ad num bank chart prod ki ij jl ia mid tests
  obtain ⟨M,tm,run⟩ := full.replaceTests H hw num bank ad chart ka prod ki ij mid.common gh gf fi fg tt
  obtain ⟨G,tg,shift⟩ := prod.orbitSlice H hw num ad tm
  refine ⟨G,tg,?_⟩
  intro r s x A B D₀ D₂ rs rx sa sb pass ok one centre dx mx seed c₂ p₁ p₃ q₃ q₁ away trial ext'
  have motion : FrozenMotion w I z o X k i l c₀ h' f x V₀ V₁ D D₀ D₂ := by
    intro π perm
    obtain ⟨y,r',t,dig,read,ts,ty,pt⟩ := shift r s x rs rx pass π perm
    obtain ⟨z',Y,Z,pz,zy,zz',off₀,off₁,ly,lz⟩ := run t s y A B ts ty sa sb pt
    exact ⟨y,r',Y,Z,dig,read,(typed full.graphs.1 zy).2,(typed full.graphs.2 zz').2,
      ly,lz,ok.transfer H ki off₀ off₁,sec' _ _ _ zy zz' pz⟩
  obtain ⟨U₀,per,fix⟩ := identityAction H w a L W
  obtain ⟨h,diag,alt'⟩ := mid.dummy H trees ad
  have lock := motion.locked H trees num bank chart ki ij jl ia full dx seed wing mid
    fix diag gf fi gh fg one centre
  have step := lock.step H trees zz tr num bank chart ki ij jl ia full dx seed wing mid
    fix diag alt' ext' away trial tests
  exact step.fuse H trees num bank chart prod full ad dx mx seed per fix

#print axioms OpenTypedChart.activeTests
end IU4102.Native
