import IU4102HighLift
import IU4102WiredSides
import IU4102TripleWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j l c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ p₄ p₅ q₀ q₁ q₂ q₃
  e₀ e₁ e₂ e₃ C E Q P A G K M B F' R Y q O θ F₀ t T S S' u v g Y₀ Y₁ D₀ D₁ Z J A₀ A₁ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

/-- A single test on the background gives both families of trials
after installing the lower prefix from any physical tape. -/
theorem DualPattern.wiredBackground (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (ad : AD w)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) :
    ∃ F, RealTests w F ∧ ∀ x b D U, val p x D → val p b U → Passes w F b →
      ∃ Z, Z ∈ X ∧ RawBelow D Z k ∧ RawAfter a U Z k ∧ GridTrials w a L W i j p₀ p₁ Z ∧
        PartTrials w a L W k i Z (Incident c₂) := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  obtain ⟨_,gg,grid⟩ := gridTrials H ad num trees bank chart ki ij ia pat.grid
  obtain ⟨_,gp,part⟩ := partTests H hw ad num bank chart ka ki ia (Incident c₂)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0)) (push a (push L (push W (push k fun _ => c₂))))
    (by intros; simp only [andS,siblingsS,incidentS,push]) pat.parts.reserve.common
  obtain ⟨F,gf,read⟩ := intersectTests H hw gg gp
  refine ⟨F,gf,?_⟩
  intro x b D U xd bu pb
  obtain ⟨pg,pp⟩ := (read b).mp pb
  obtain ⟨Z,zx,head,post⟩ := chart.highSplice H ha (.inl ka)
    (typed chart.fn xd).2 (typed chart.fn bu).2
  have ik : i ∉ k := fun h => asymm H (succMem ki) h
  have jk : j ∉ k := fun h => ik ((ordMember ha ka).1 j h i (succMem ij))
  exact ⟨Z,zx,head,post,(grid b U bu pg).after post ia ik jk,
    (part b U bu pp).after H hw ha ka ki ia post⟩

/-- Extend the two prepared wings over the same background, retaining
the reserve trials on the middle diagram. -/
theorem DualPattern.wiredMiddle (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j
      c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Y₀ A₀ D₀)
    (right : PreparedSide w a L W k i j l c₄ p₃ q₃ e₃ Y₁ A₁ D₁)
    (post₀ : PostCopy w a L W k i j l p₂ e₂ D₀)
    (post₁ : PostCopy w a L W k i j l p₃ e₃ D₁)
    (dj : val B Y₀ J) (sp : SimplePrefix E J k) (pre : RawBelow Y₀ Y₁ k)
    (zx : Z ∈ X) (head : RawBelow Y₀ Z k) (grid : GridTrials w a L W i j p₀ p₁ Z)
    (reserve : PartTrials w a L W k i Z (Incident c₂)) :
    ∃ D₂, MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄
        p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      PartTrials w a L W k i D₂ (Incident c₂) := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  obtain ⟨J',zj⟩ := total data.family zx
  have pairRead : ReadDiagrams w a L W P A G K M C E Q X B Y₀ Z J J' :=
    ⟨data.toFixedBank,hw,ha,trees.ladders,tw,dj,zj⟩
  have simple : SimplePrefix E J' k := fun r rk t' rt =>
    sp r rk t' ((pairRead.commonRead H ka head r rk t').mpr rt)
  have ends : OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Z :=
    ⟨(data.raw D₀).mpr left.raw,(data.raw D₁).mpr right.raw,zx,left.pre.symm.trans head,
      right.pre.symm.trans (pre.symm.trans head),left.bits,right.bits,left.extra,right.extra,J',zj,simple⟩
  obtain ⟨D₂,mid,seed⟩ := pat.extendOuter H data hw ha trees.ladders tw ka ki ends
  have ext' := mid.extensionsFrom H hw ha ia ki ij pat seed
    left.trials right.trials left.lower right.lower grid
  exact ⟨D₂,mid,tripleWindows H trees num bank chart mask pair' ka ki ij jl ia pat
    seed ext' post₀ post₁,mid.reserveTrials H hw reserve⟩

#print axioms DualPattern.wiredBackground
#print axioms DualPattern.wiredMiddle
end IU4102.Native
