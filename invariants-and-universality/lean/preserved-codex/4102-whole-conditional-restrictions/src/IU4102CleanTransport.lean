import IU4102PinnedBottom
import IU4102FiniteFit
import IU4102BareFusion
import IU4102CrossBanks
import IU4102FusionStrongerTest
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU16410 IU823FO IU4101ChartLift
universe u
variable {M : Model.{u}}
attribute [local instance] instRosterMem
variable {a L W I z o e N₀ X p z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁
  P U₀ U₁ Y₀ Y₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' m n : M.obj}

theorem DiagramMove.readBottom (zz : IU4102.void z₀)
    (mv : DiagramMove M.omega a L W U₀ D₀ Y₀) (mn : IU4102.rel U₀ z₀ m n) :
    read M (read M D₀ z₀) m = read M (read M Y₀ z₀) n := by
  obtain ⟨za,mw,_⟩ := mv.per.types mn
  obtain ⟨x,f,hf,mx⟩ := mv.source.cellAt za mw
  obtain ⟨g,hg,nx⟩ := mv.bottomFixed zz mn ⟨f,hf,mx⟩
  rw [read_old mv.source.family hf,read_old mv.target.family hg,
    read_old (mv.source.roster hf) mx,read_old (mv.target.roster hg) nx]

theorem BottomClean.transport (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (mv : DiagramMove M.omega a L W U₀ D₀ Y₀) (clean : BottomClean z₀ P D₀) :
    BottomClean z₀ P Y₀ := by
  constructor
  · intro m n mw nw eq
    obtain ⟨r,rm⟩ := mv.per.ontoAt za mw
    obtain ⟨s,sn⟩ := mv.per.ontoAt za nw
    rw [← mv.readBottom zz rm,← mv.readBottom zz sn] at eq
    cases clean.1 _ _ (mv.per.types rm).2.1 (mv.per.types sn).2.1 eq
    exact mv.per.single rm sn
  intro n nw
  obtain ⟨r,rn⟩ := mv.per.ontoAt za nw
  rw [← mv.readBottom zz rn]
  exact clean.2 _ (mv.per.types rn).2.1

/-- At a zero split use the transported sharing relation. Above zero the
actions have the same bottom permutation by their prefix agreement. -/
theorem CleanPair.transport (H : IU4102.ZF M.obj) (ha : IU4102.ord a) (ka : M.mem k a)
    (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (banks : CrossBanks M.omega a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
      c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)
    (mv₀ : DiagramMove M.omega a L W U₀ D₀ Y₀) (mv₁ : DiagramMove M.omega a L W U₁ D₁ Y₁)
    (clean : CleanPair z₀ k c₀ c₁ P D₀ D₁) :
    CleanPair z₀ k c₀' c₁' P Y₀ Y₁ := by
  refine ⟨clean.1.transport zz za mv₀,clean.2.1.transport zz za mv₁,?_⟩
  intro m n mw nw eq
  obtain ⟨r,rm⟩ := banks.left.ontoAt za mw
  obtain ⟨s,sn⟩ := banks.right.ontoAt za nw
  rw [← mv₀.readBottom zz rm,← mv₁.readBottom zz sn] at eq
  rcases clean.2.2 r s (banks.left.types rm).2.1 (banks.right.types sn).2.1 eq with
    ⟨zk,sh⟩|⟨nk,rfl⟩
  · cases IU4103.emptyEq H zz zk
    exact .inl ⟨zk,(banks.common _ _ _ _ rm sn).mp sh⟩
  have low : M.mem z₀ k := by
    rcases IU4103.comparable H ha za ka with (h|rfl)|h
    · exact h
    · exact (nk zz).elim
    exact (zz _ h).elim
  exact .inr ⟨nk,banks.right.single ((banks.prefixBank _ low _ _).mp rm) sn⟩

theorem CleanPair.joint (H : IU4102.ZF M.obj) (ha : IU4102.ord a) (ka : M.mem k a)
    (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (banks : JointBanks M.omega a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (mv₀ : DiagramMove M.omega a L W U₀ D₀ Y₀) (mv₁ : DiagramMove M.omega a L W U₁ D₁ Y₁)
    (clean : CleanPair z₀ k c₀ c₁ P D₀ D₁) :
    CleanPair z₀ k c₀ c₁ P Y₀ Y₁ := by
  have same : CrossBanks M.omega a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
      c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ :=
    ⟨banks.left,banks.right,banks.prefixBank,banks.common,banks.common₀,banks.common₁,
      banks.group₀,banks.group₁,banks.members,banks.members₀,banks.members₁,banks.extra₀,banks.extra₁⟩
  exact clean.transport H ha ka zz za same mv₀ mv₁

theorem PinnedBottom.windowPins (H : IU4102.ZF M.obj) (ha : IU4102.ord a) (ka : M.mem k a)
    (zz : IU4102.void z₀) (za : M.mem z₀ a) (graphs : RawChart M.omega X V₀ V₁)
    (clean : CleanPair z₀ k c₀ c₁ P D₀ D₁) (pins : PinnedBottom z₀ k c₀ c₁ P V₀ V₁ D) :
    WindowPins M.omega a L W I z o N₀ z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁ := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win joint _ _ l b n lw bw nw
  have ok := clean.joint H ha ka zz za joint win.move₀ win.move₁
  obtain ⟨r,Y,Z,sr,pass,ry,rz,by',bz⟩ :=
    pins s Y₀ Y₁ win.code₀ win.code₁ ok l b n lw bw nw
  exact ⟨r,Y,Z,(IU4103.typed graphs.1 ry).1,sr,pass,ry,rz,
    fun m x mb => (by' m x mb).symm,fun m x mb => (bz m x mb).symm⟩

variable {C E Q P₀ A G K M₀ B F' R Y q O t F₀ J u v : M.obj}
variable {priv₀ priv₁ local₀ local₁ : Prop}

theorem FiniteFit.notObserved (H : IU4102.ZF M.obj) (trees : AddressTrees M.omega a L W)
    (data : FixedDiagram M.omega a L C E Q W P₀ A G K M₀ X B F' R Y q O)
    (tw : IU4102.tower M.omega a L C E Q)
    (gt : IU4102.graph t (IU4102.el X) (IU4102.cls (IU4102.el X) (IU4102.meet R a)))
    (rt : ∀ x S, IU4102.val t x S → IU4101.rawClass X R a x S)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega a I z o e N₀)
    (chart : PhysicalChart M.omega a I z o N₀ X p)
    (prod : StreamProduct M.omega u v) (ad : IU4102.AD M.omega)
    (ka : M.mem k a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (left : PairSide M.omega a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide M.omega a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (in₀ : M.mem D₀ X) (in₁ : M.mem D₁ X)
    (seed : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    (full : OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (clean : CleanPair z₀ k c₀ c₁ P D₀ D₁) (pins : PinnedBottom z₀ k c₀ c₁ P V₀ V₁ D)
    (neg : TestsNegative M.omega F₀ t J k V₀ V₁ D)
    (fit : FiniteFit M.omega a L W I z o N₀ z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D₀ D₁) :
    ∀ h f b, IU4102.val F₀ h f → IU4102.val J h b → M.mem k b → ¬ Observed t f D₀ D₁ := by
  have finite := fit.service H trees num bank chart ka ki ij left right seed full neg.1
    (pins.windowPins H trees.height ka zz za full.graphs clean)
  exact neg.notObserved H trees data tw gt rt
    (finite.fuseBare H trees num bank chart prod ad in₀ in₁ seed full.toFullTypedChart)

#print axioms DiagramMove.readBottom
#print axioms BottomClean.transport
#print axioms CleanPair.transport
#print axioms CleanPair.joint
#print axioms PinnedBottom.windowPins
#print axioms FiniteFit.notObserved
end IU4102.Native
