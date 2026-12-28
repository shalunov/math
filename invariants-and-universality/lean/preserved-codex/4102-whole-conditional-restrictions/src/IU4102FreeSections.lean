import IU4102FreeSpreadLeft
import IU4102FreeSpreadRight
import IU4102PassThrough
import IU4102FreeProtected
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {r f G : V}

/-- The free coordinates have a residual test on a common prefix. -/
theorem OpenTypedChart.freeSections (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (tests : RealTests w G) :
    ∃ J, RealTests w J ∧ ∀ q x b y h D T, val u q x → val v q b → val u b y → val v b h →
      val p y D → val p h T → Passes w J q → ∃ F, RealTests w F ∧
      ∀ z Y, val p z Y → Passes w F z → ∃ s A B m, val V₀ s A ∧ val V₁ s B ∧
        val u m s ∧ val v m x ∧ Passes w G m ∧ RawBelow Y A k ∧
        FreeWing i j c₃ r f t D A ∧ FreeCentre i c₀ p₀ q₀ T B := by
  have hw := trees.nats
  have ha := trees.height
  obtain ⟨R,rep⟩ := mid.classes.representatives H ad trees
  obtain ⟨P,spec⟩ := freeCodes H w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁
  have closed := spec.closed H hw num bank chart prod full ki ij
  have cover := spec.cover H hw ha chart prod full ki ij ia wing mid rp tp fi desc
  have left := spec.left H hw ha num bank chart prod full ki ij ia wing mid rp tp fi desc
  have right := spec.right H hw ha num bank chart prod full ki ij ia mid rep
  obtain ⟨J,gj,serve⟩ := prod.passThroughPrefix H hw ad closed cover left right tests
  refine ⟨J,gj,?_⟩
  intro q x b y h D T qx qb by' bh yd ht ok
  obtain ⟨F,gf,run⟩ := serve _ _ _ _ _ qx qb by' bh ok
  refine ⟨F,gf,?_⟩
  intro z Y zy pz
  obtain ⟨u',v',s,m,ub,uz,live,vu,vs,ms,mx,pass⟩ := run z (typed chart.fn zy).1 pz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,A,B,vu',vs',ub',uz',by'',bh',yd',ht',zy',sa,sb,rest⟩ :=
    (spec _).mp live
  cases unique prod.fst vu vu'
  cases unique prod.snd vs vs'
  cases unique prod.fst ub ub'
  cases unique prod.snd uz uz'
  cases unique prod.fst by' by''
  cases unique prod.snd bh bh'
  cases unique chart.fn yd yd'
  cases unique chart.fn ht ht'
  cases unique chart.fn zy zy'
  exact ⟨s,A,B,m,sa,sb,ms,mx,pass,rest⟩

variable {h' f' : V}

theorem OpenTypedChart.freeTests (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (gf : maps f' w w) (injf : inj f') (gh : WingLabels w c₃ c₀ f' g h') (fg : ApartRows f' g)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (tests : RealTests w G) :
    ∃ J, RealTests w J ∧ ∀ q x b y h D T, val u q x → val v q b → val u b y → val v b h →
      val p y D → val p h T → Passes w J q → ∃ F, RealTests w F ∧
      ∀ z' Y D₀ D₂, val p z' Y → Passes w F z' → RawBelow Y D₀ k →
      FreeWing i j c₃ r f t D D₀ →
      (∀ m n, m ∈ w → Incident c₀ n →
        (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n)) →
      LabelRead w I z o k h' D₀ x → LabelRead w I z o k f' D₂ x →
      D₀ ∈ X → D₂ ∈ X → TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂ →
      ∀ c₂ p₁ p₃ q₃ q₁, ApartRows c₀ c₂ → PartTrials w a L W k i D₂ (Incident c₂) →
      MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂ →
      TwoMeetsBelow w a L W l j V₀ V₁ G D₀ D₂ := by
  obtain ⟨G',gg,go⟩ := full.activeTests H trees zz tr num bank chart prod ad ki ij jl ia
    wing mid gf injf gh fg tests
  obtain ⟨J,gj,run⟩ := full.freeSections H trees ad num bank chart prod ki ij ia
    wing mid rp tp fi desc gg
  refine ⟨J,gj,?_⟩
  intro q x b y h D T qx qb by' bh yd ht ok
  obtain ⟨F,ff,serve⟩ := run q x b y h D T qx qb by' bh yd ht ok
  refine ⟨F,ff,?_⟩
  intro z' Y D₀ D₂ zy pz low free mask left right dx tx seed
  obtain ⟨s,A,B,m,sa,sb,ms,mx,pass,pre,one,two⟩ := serve z' Y zy pz
  obtain ⟨ax,_,typed'⟩ := (full.exactRange _ _).mp ⟨s,sa,sb⟩
  have first := low.symm.trans pre
  have lock := free.protected H ki ij jl wing mid rp tp desc ((chart.space _).mp dx)
    ((chart.space _).mp ax) seed.2.2.1 seed.2.2.2.2.2.1 typed' one two mask first
    (seed.1.symm.trans first)
  exact go m s x A B D₀ D₂ ms mx sa sb pass lock left right dx tx seed

#print axioms OpenTypedChart.freeSections
#print axioms OpenTypedChart.freeTests
end IU4102.Native
